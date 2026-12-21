/*
 * mini_drat.c — Independent, zero-trust, forward DRAT (RUP + RAT) verifier.
 *
 * Strictly checks every added clause C in a DRAT proof:
 *   1. Either C is RUP (Reverse Unit Propagation from ¬C derives a conflict in F),
 *   2. Or C is RAT on pivot p = C[0] (for every active clause D in F containing ¬p,
 *      either (C \ {p}) U (D \ {¬p}) is tautological or it is RUP in F).
 *   3. Proof MUST derive the empty clause (0) via RUP (or F already contains 0).
 *   4. Deletions remove one matching active clause from F (always sound).
 *
 * Uses two-watched-literals unit propagation (or clean direct watchlists) for speed
 * AND complete correctness. Written from scratch by Independent Skeptical Referee.
 */

#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>

typedef struct {
    int *lits;
    int len;
    int active;
    uint64_t hash;
    int next_bucket;
} Clause;

static Clause *clauses = NULL;
static int n_clauses = 0;
static int cap_clauses = 0;
static int max_var = 0;

/* Hash table for fast deletion lookup */
#define HT_SIZE (1 << 18)
#define HT_MASK (HT_SIZE - 1)
static int ht_head[HT_SIZE];

/* Occurrence lists for ¬p lookup in RAT checks AND watch lists for BCP */
typedef struct {
    int *data;
    int len;
    int cap;
} IntVec;

static IntVec *watches = NULL; /* indexed by lit_idx(lit) = 2*var + (lit < 0) */
static int n_lits_cap = 0;

/* Assignment state: 0 = unassigned, 1 = true, -1 = false */
static signed char *val = NULL;
static int *trail = NULL;
static int trail_len = 0;
static int trail_cap = 0;

static inline int lit_idx(int lit) {
    int v = lit > 0 ? lit : -lit;
    return (v << 1) | (lit < 0 ? 1 : 0);
}

static inline int lit_val(int lit) {
    int v = lit > 0 ? lit : -lit;
    signed char a = val[v];
    return lit > 0 ? a : -a;
}

static void ensure_var(int v) {
    if (v <= max_var) return;
    int old_cap = n_lits_cap;
    int new_max = v;
    int new_lits = 2 * (new_max + 2);
    if (new_lits > old_cap) {
        int grown = old_cap ? old_cap : 1024;
        while (grown < new_lits) grown *= 2;
        watches = (IntVec *)realloc(watches, grown * sizeof(IntVec));
        for (int i = old_cap; i < grown; i++) {
            watches[i].data = NULL;
            watches[i].len = 0;
            watches[i].cap = 0;
        }
        val = (signed char *)realloc(val, (grown / 2) * sizeof(signed char));
        memset(val + (old_cap / 2), 0, ((grown - old_cap) / 2) * sizeof(signed char));
        trail = (int *)realloc(trail, (grown / 2) * sizeof(int));
        trail_cap = grown / 2;
        n_lits_cap = grown;
    }
    max_var = new_max;
}

static void vec_push(IntVec *v, int x) {
    if (v->len == v->cap) {
        v->cap = v->cap ? v->cap * 2 : 8;
        v->data = (int *)realloc(v->data, v->cap * sizeof(int));
    }
    v->data[v->len++] = x;
}

static uint64_t clause_hash(const int *lits, int len) {
    uint64_t h = 0;
    for (int i = 0; i < len; i++) {
        uint64_t x = (uint64_t)(uint32_t)lits[i] * 0x9e3779b97f4a7c15ULL;
        h ^= x ^ (x >> 30);
    }
    return h;
}

static int cmp_int(const void *a, const void *b) {
    int x = *(const int *)a, y = *(const int *)b;
    return (x > y) - (x < y);
}

/* Returns 1 if tautology, else deduplicates in-place and updates *plen */
static int normalize_clause(int *lits, int *plen) {
    int n = *plen;
    if (n <= 1) return 0;
    /* Check tautology & remove duplicates while preserving lits[0] (RAT pivot!) */
    int pivot = lits[0];
    int out = 0;
    for (int i = 0; i < n; i++) {
        int li = lits[i];
        int dup = 0;
        for (int j = 0; j < out; j++) {
            if (lits[j] == li) { dup = 1; break; }
            if (lits[j] == -li) return 1; /* tautology */
        }
        if (!dup) lits[out++] = li;
    }
    (void)pivot;
    *plen = out;
    return 0;
}

/* Unit clauses tracked separately so BCP always processes them immediately */
static IntVec unit_clauses = {NULL, 0, 0};

static int add_clause(const int *lits, int len) {
    if (n_clauses == cap_clauses) {
        cap_clauses = cap_clauses ? cap_clauses * 2 : 1024;
        clauses = (Clause *)realloc(clauses, cap_clauses * sizeof(Clause));
    }
    int cid = n_clauses++;
    Clause *c = &clauses[cid];
    c->len = len;
    c->active = 1;
    c->lits = (int *)malloc((len > 0 ? len : 1) * sizeof(int));
    for (int i = 0; i < len; i++) {
        c->lits[i] = lits[i];
        ensure_var(lits[i] > 0 ? lits[i] : -lits[i]);
    }
    c->hash = clause_hash(lits, len);
    int b = (int)(c->hash & HT_MASK);
    c->next_bucket = ht_head[b];
    ht_head[b] = cid;

    if (len == 1) {
        vec_push(&unit_clauses, cid);
    } else if (len >= 2) {
        vec_push(&watches[lit_idx(c->lits[0])], cid);
        vec_push(&watches[lit_idx(c->lits[1])], cid);
    }
    return cid;
}

static int same_clause_set(const Clause *c, const int *lits, int len) {
    if (c->len != len) return 0;
    for (int i = 0; i < len; i++) {
        int found = 0;
        for (int j = 0; j < len; j++) {
            if (c->lits[j] == lits[i]) { found = 1; break; }
        }
        if (!found) return 0;
    }
    return 1;
}

static void delete_clause(const int *lits, int len) {
    uint64_t h = clause_hash(lits, len);
    int b = (int)(h & HT_MASK);
    int prev = -1;
    int cur = ht_head[b];
    while (cur != -1) {
        Clause *c = &clauses[cur];
        if (c->active && c->hash == h && same_clause_set(c, lits, len)) {
            c->active = 0;
            if (prev == -1) ht_head[b] = c->next_bucket;
            else clauses[prev].next_bucket = c->next_bucket;
            return;
        }
        prev = cur;
        cur = c->next_bucket;
    }
}

static inline int assign_lit(int lit) {
    int lv = lit_val(lit);
    if (lv == 1) return 1;      /* already true */
    if (lv == -1) return 0;     /* conflict! */
    int v = lit > 0 ? lit : -lit;
    val[v] = (lit > 0) ? 1 : -1;
    trail[trail_len++] = v;
    return 1;
}

static void undo_to(int saved) {
    while (trail_len > saved) {
        int v = trail[--trail_len];
        val[v] = 0;
    }
}

/* Propagate from qhead up to trail_len using 2-watched literals + active unit clauses.
 * Returns 1 if CONFLICT derived, 0 otherwise. */
static int propagate(int qhead) {
    /* First enqueue all active unit clauses */
    int w_out = 0;
    for (int i = 0; i < unit_clauses.len; i++) {
        int cid = unit_clauses.data[i];
        Clause *c = &clauses[cid];
        if (!c->active) continue;
        unit_clauses.data[w_out++] = cid;
        if (!assign_lit(c->lits[0])) return 1;
    }
    unit_clauses.len = w_out;

    while (qhead < trail_len) {
        int v = trail[qhead++];
        int false_lit = (val[v] == 1) ? -v : v;
        IntVec *wl = &watches[lit_idx(false_lit)];
        int out = 0;
        int i = 0;
        while (i < wl->len) {
            int cid = wl->data[i++];
            Clause *c = &clauses[cid];
            if (!c->active) continue; /* lazily drop deleted clause from watchlist */
            /* Make sure c->lits[1] is false_lit */
            if (c->lits[0] == false_lit) {
                int tmp = c->lits[0]; c->lits[0] = c->lits[1]; c->lits[1] = tmp;
            }
            if (lit_val(c->lits[0]) == 1) {
                wl->data[out++] = cid;
                continue;
            }
            /* Look for a new watch among lits[2..len-1] */
            int moved = 0;
            for (int k = 2; k < c->len; k++) {
                if (lit_val(c->lits[k]) != -1) {
                    int tmp = c->lits[1]; c->lits[1] = c->lits[k]; c->lits[k] = tmp;
                    vec_push(&watches[lit_idx(c->lits[1])], cid);
                    moved = 1;
                    break;
                }
            }
            if (moved) continue;
            wl->data[out++] = cid;
            /* No replacement watch found: c->lits[0] must be true or conflict! */
            if (!assign_lit(c->lits[0])) {
                /* Copy remaining watches before returning */
                while (i < wl->len) wl->data[out++] = wl->data[i++];
                wl->len = out;
                return 1;
            }
        }
        wl->len = out;
    }
    return 0;
}

static int check_rup(const int *lits, int len) {
    int saved = trail_len;
    int conflict = 0;
    for (int i = 0; i < len; i++) {
        ensure_var(lits[i] > 0 ? lits[i] : -lits[i]);
        if (!assign_lit(-lits[i])) {
            conflict = 1;
            break;
        }
    }
    if (!conflict) {
        conflict = propagate(saved);
    }
    undo_to(saved);
    return conflict;
}

static int check_rat(const int *lits, int len) {
    if (len == 0) return 0;
    int pivot = lits[0];
    int neg_pivot = -pivot;
    /* Check EVERY active clause D containing neg_pivot */
    for (int cid = 0; cid < n_clauses; cid++) {
        Clause *d = &clauses[cid];
        if (!d->active) continue;
        int has_np = 0;
        for (int j = 0; j < d->len; j++) {
            if (d->lits[j] == neg_pivot) { has_np = 1; break; }
        }
        if (!has_np) continue;
        /* Build resolvent R = (C \ {pivot}) U (D \ {neg_pivot}) and check tautology or RUP */
        int saved = trail_len;
        int ok = 0; /* 1 if tautology or conflict */
        for (int i = 0; i < len; i++) {
            if (lits[i] == pivot) continue;
            if (!assign_lit(-lits[i])) { ok = 1; break; }
        }
        if (!ok) {
            for (int j = 0; j < d->len; j++) {
                if (d->lits[j] == neg_pivot) continue;
                /* If -d->lits[j] conflicts with existing assignment, either d->lits[j] was already
                 * assigned true (meaning -d->lits[j] in R => tautology!) or duplicate! */
                int lv = lit_val(-d->lits[j]);
                if (lv == -1) { ok = 1; break; } /* tautology in resolvent! */
                if (lv == 0) assign_lit(-d->lits[j]);
            }
        }
        if (!ok) {
            ok = propagate(saved);
        }
        undo_to(saved);
        if (!ok) return 0;
    }
    return 1;
}

static int read_int(FILE *f, int *out) {
    int c;
    while ((c = fgetc(f)) != EOF) {
        if (c == ' ' || c == '\t' || c == '\r' || c == '\n') continue;
        if (c == 'c') {
            while ((c = fgetc(f)) != EOF && c != '\n') {}
            continue;
        }
        break;
    }
    if (c == EOF) return 0;
    if (c == 'p') {
        while ((c = fgetc(f)) != EOF && c != '\n') {}
        return read_int(f, out);
    }
    if (c == 'd') {
        *out = 0x7fffffff; /* sentinel for deletion */
        return 1;
    }
    int sign = 1;
    if (c == '-') { sign = -1; c = fgetc(f); }
    if (c < '0' || c > '9') return -1;
    int v = 0;
    while (c >= '0' && c <= '9') {
        v = v * 10 + (c - '0');
        c = fgetc(f);
    }
    *out = sign * v;
    return 1;
}

int main(int argc, char **argv) {
    if (argc != 3) {
        fprintf(stderr, "Usage: %s <cnf> <drat>\n", argv[0]);
        return 2;
    }
    memset(ht_head, -1, sizeof(ht_head));

    FILE *fcnf = fopen(argv[1], "r");
    if (!fcnf) { perror("open cnf"); return 2; }
    int buf_cap = 4096;
    int *buf = (int *)malloc(buf_cap * sizeof(int));
    int blen = 0;
    int tok, r;
    int has_empty = 0;

    while ((r = read_int(fcnf, &tok)) > 0) {
        if (tok == 0) {
            if (blen == 0) has_empty = 1;
            int taut = normalize_clause(buf, &blen);
            if (!taut) add_clause(buf, blen);
            blen = 0;
        } else {
            if (blen == buf_cap) { buf_cap *= 2; buf = (int *)realloc(buf, buf_cap * sizeof(int)); }
            buf[blen++] = tok;
        }
    }
    fclose(fcnf);
    if (r < 0 || blen != 0) {
        fprintf(stderr, "ERROR: malformed CNF\n");
        return 2;
    }
    if (has_empty) {
        printf("MINI_DRAT_VERIFIED (trivial empty clause in CNF)\n");
        return 0;
    }

    FILE *fprf = fopen(argv[2], "r");
    if (!fprf) { perror("open drat"); return 2; }
    int is_del = 0;
    int step = 0;
    int rup_cnt = 0, rat_cnt = 0, del_cnt = 0;
    int verified = 0;

    while ((r = read_int(fprf, &tok)) > 0) {
        if (tok == 0x7fffffff) {
            if (blen != 0) { fprintf(stderr, "ERROR: unexpected 'd' mid-clause\n"); return 1; }
            is_del = 1;
            continue;
        }
        if (tok == 0) {
            step++;
            if (is_del) {
                int taut = normalize_clause(buf, &blen);
                if (!taut) delete_clause(buf, blen);
                del_cnt++;
            } else {
                int taut = normalize_clause(buf, &blen);
                if (!taut) {
                    if (blen == 0) {
                        if (!check_rup(buf, 0)) {
                            fprintf(stderr, "REJECTED at step %d: empty clause is NOT RUP\n", step);
                            return 1;
                        }
                        rup_cnt++;
                        verified = 1;
                        break;
                    }
                    if (check_rup(buf, blen)) {
                        rup_cnt++;
                    } else if (check_rat(buf, blen)) {
                        rat_cnt++;
                    } else {
                        fprintf(stderr, "REJECTED at step %d: clause (len=%d) is neither RUP nor RAT\n", step, blen);
                        return 1;
                    }
                    add_clause(buf, blen);
                }
            }
            blen = 0;
            is_del = 0;
        } else {
            if (blen == buf_cap) { buf_cap *= 2; buf = (int *)realloc(buf, buf_cap * sizeof(int)); }
            buf[blen++] = tok;
        }
    }
    fclose(fprf);
    if (r < 0) {
        fprintf(stderr, "ERROR: malformed DRAT proof\n");
        return 1;
    }
    if (!verified) {
        fprintf(stderr, "REJECTED: proof ended without deriving empty clause\n");
        return 1;
    }
    printf("MINI_DRAT_VERIFIED steps=%d rup=%d rat=%d del=%d\n", step, rup_cnt, rat_cnt, del_cnt);
    return 0;
}
