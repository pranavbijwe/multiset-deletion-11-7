#!/usr/bin/env python3
"""
Stdlib-only standalone replay for aut-obstructions:
audited automorphism obstructions of M(11, 7) = 1769.

Rebuilds W_7, W_6, W_5 and the 18 global rows from raw multisets, enumerates
all 4,398 row-feasible size-1769 profiles by exact rational Gauss-Jordan,
verifies every orbit/fixed-word/self-collision count used in the proof,
rebuilds all 494 nontrivial C_7(7,1^4) CNFs plus the 3,904 trivial empty-clause
instances and the C_5(5,1^6), C_3(3^1,1^8), C_2(2,1^9) x_14 CNFs, verifies
100% of the shipped pure-RUP DRAT proofs with a freshly compiled mini_drat
(0 RAT), runs planted positive and corrupted negative controls on every CNF
encoder, and checks the W_1768 / Aut(W_1768) ~= C_10 facts.

No pickles, no external packages, no hardcoded absolute paths.
"""
import argparse
import collections
import hashlib
import itertools
import json
import math
import os
import re
import subprocess
import sys
import tarfile
import tempfile
import time
from fractions import Fraction

ROOT = os.path.dirname(os.path.abspath(__file__))
EXPECTED_PROFILES_SHA256 = (
    "252bcdb184dabe0bf4a6565e065a22f792ef8139860e2ea4a833172f130d57bd"
)


def sha256_file(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def canonical_cnf_bytes(nv, clauses):
    """Deterministic canonical form of a CNF clause multiset (order-independent)."""
    ordered = sorted(tuple(c) for c in clauses)
    lines = [" ".join(map(str, c)) + " 0" for c in ordered]
    return (f"p cnf {nv} {len(clauses)}\n" + "\n".join(lines) + "\n").encode("ascii")


def write_cnf(path, nv, clauses):
    lines = [" ".join(map(str, c)) + " 0" for c in clauses]
    with open(path, "w") as f:
        f.write(f"p cnf {nv} {len(clauses)}\n")
        f.write("\n".join(lines))
        f.write("\n")


# ---------------------------------------------------------------------------
# 1. Raw multisets W_7, W_6, W_5 and the 18 global inequalities
# ---------------------------------------------------------------------------

PARTS7 = [
    (7,), (6, 1), (5, 2), (5, 1, 1), (4, 3), (4, 2, 1), (4, 1, 1, 1),
    (3, 3, 1), (3, 2, 2), (3, 2, 1, 1), (3, 1, 1, 1, 1),
    (2, 2, 2, 1), (2, 2, 1, 1, 1), (2, 1, 1, 1, 1, 1), (1, 1, 1, 1, 1, 1, 1),
]
PARTS6 = [
    (6,), (5, 1), (4, 2), (4, 1, 1), (3, 3), (3, 2, 1), (3, 1, 1, 1),
    (2, 2, 2), (2, 2, 1, 1), (2, 1, 1, 1, 1), (1, 1, 1, 1, 1, 1),
]
P7I = {p: i for i, p in enumerate(PARTS7)}
P6I = {p: i for i, p in enumerate(PARTS6)}
EXPECTED_CAPS = [11, 110, 110, 495, 55, 990, 1320, 165, 1980, 2310,
                 462, 550, 550, 440, 2475, 1122, 4400, 2750]


def gen_multisets(deg, k=11):
    res = []
    def rec(i, rem, cur):
        if i == k - 1:
            res.append(tuple(cur + [rem]))
            return
        for v in range(rem + 1):
            rec(i + 1, rem - v, cur + [v])
    rec(0, deg, [])
    return res


def word_type(w):
    return tuple(sorted((a for a in w if a > 0), reverse=True))


def build_world():
    W7 = gen_multisets(7, 11)
    W6 = gen_multisets(6, 11)
    W5 = gen_multisets(5, 11)
    assert len(W7) == math.comb(17, 7) == 19448
    assert len(W6) == math.comb(16, 6) == 8008
    assert len(W5) == math.comb(15, 5) == 3003
    W7P = [P7I[word_type(w)] for w in W7]
    W6P = [P6I[word_type(w)] for w in W6]
    W7I = {w: i for i, w in enumerate(W7)}
    W6I = {w: i for i, w in enumerate(W6)}

    def raw_shadows(w):
        out = []
        for i, v in enumerate(w):
            if v > 0:
                z = list(w)
                z[i] -= 1
                out.append(W6I[tuple(z)])
        return out

    W7SH = [raw_shadows(w) for w in W7]
    CAPS = [sum(1 for t in W6P if t == q) for q in range(11)]
    rep7 = [next(i for i, t in enumerate(W7P) if t == p) for p in range(15)]
    ROWS = [[sum(1 for zi in W7SH[rep7[t]] if W6P[zi] == q)
             for t in range(15)] for q in range(11)]
    # Every word of a given type has identical shadow type counts
    for i, sh in enumerate(W7SH):
        cnt = [0] * 11
        for zi in sh:
            cnt[W6P[zi]] += 1
        for q in range(11):
            assert cnt[q] == ROWS[q][W7P[i]]

    def count_type_W5(pat):
        return sum(1 for w in W5 if word_type(w) == pat)

    def rem_two_row(resid, only_ones):
        row = []
        for pat in PARTS7:
            c = 0
            for a, b in itertools.combinations(range(len(pat)), 2):
                if only_ones and not (pat[a] == 1 and pat[b] == 1):
                    continue
                rem = sorted(
                    [pat[k] - (1 if k in (a, b) else 0) for k in range(len(pat))
                     if pat[k] - (1 if k in (a, b) else 0) > 0],
                    reverse=True)
                if tuple(rem) == resid:
                    c += 1
            row.append(c)
        return row

    ROWS.append(rem_two_row((4, 1), False))
    CAPS.append(5 * count_type_W5((4, 1)))
    ROWS.append(rem_two_row((3, 2), False))
    CAPS.append(5 * count_type_W5((3, 2)))
    ROWS.append(rem_two_row((3, 2), True))
    CAPS.append(4 * count_type_W5((3, 2)))
    ROWS.append(rem_two_row((2, 2, 1), False))
    CAPS.append(5 * count_type_W5((2, 2, 1)))
    ROWS.append([0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 3, 0, 0, 0, 0])
    CAPS.append(1122)
    ROWS.append([0, 0, 1, 2, 1, 2, 3, 4, 2, 5, 8, 0, 0, 0, 0])
    CAPS.append(4400)
    ROWS.append([0, 0, 1, 2, 1, 2, 3, 2, 2, 3, 4, 0, 0, 0, 0])
    CAPS.append(2750)
    assert CAPS == EXPECTED_CAPS
    return {
        "W7": W7, "W6": W6, "W5": W5, "W7P": W7P, "W6P": W6P,
        "W7I": W7I, "W6I": W6I, "W7SH": W7SH, "ROWS": ROWS, "CAPS": CAPS,
    }


def verify_dual(ROWS, CAPS, world):
    # Exact integer dual identity: 118|C| + 28 x1 <= 97 x14 + 206294
    y = [118, 28, 59, 0, 54, 23, 0, 46, 16, 23, 3, 26, 0, 0, 8, 25, 0, 5]
    lhs = [sum(y[r] * ROWS[r][t] for r in range(18)) for t in range(15)]
    rhs = sum(y[r] * CAPS[r] for r in range(18))
    assert lhs == [118, 146] + [118] * 12 + [21], lhs
    assert rhs == 206294
    # Corollaries
    assert 118 * 1769 - 206294 == 2448 and (2448 + 96) // 97 == 26
    assert (97 * 15 + 206294) // 118 == 1760
    assert (97 * 3 + 206294) // 118 == 1750
    assert (97 * 22 + 206294) // 118 == 1766
    # (The exact slack identity 1680|C| + sum w_j s_j = 2973960 is rebuilt
    #  below by exact rational Gauss-Jordan.)
    print("[1] raw multisets 19,448 / 8,008 / 3,003; 18 rows/caps; exact dual OK",
          flush=True)


# ---------------------------------------------------------------------------
# 2. Exact rational Gauss-Jordan enumeration of all 4,398 profiles
# ---------------------------------------------------------------------------

def gauss_jordan_inv(mat):
    n = len(mat)
    A = [[Fraction(mat[i][j]) for j in range(n)] +
         [Fraction(1 if i == j else 0) for j in range(n)] for i in range(n)]
    for col in range(n):
        piv = None
        for r in range(col, n):
            if A[r][col] != 0:
                piv = r
                break
        if piv is None:
            return None
        A[col], A[piv] = A[piv], A[col]
        pv = A[col][col]
        A[col] = [v / pv for v in A[col]]
        for r in range(n):
            if r != col and A[r][col] != 0:
                f = A[r][col]
                A[r] = [A[r][j] - f * A[col][j] for j in range(2 * n)]
    return [row[n:] for row in A]


def enum_weighted_sum(weights, target):
    res = []
    cur = [0] * len(weights)
    def rec(idx, rem):
        if idx == len(weights) - 1:
            w = weights[idx][1]
            if rem % w == 0:
                cur[idx] = rem // w
                res.append(tuple(cur))
            return
        w = weights[idx][1]
        for v in range(rem // w + 1):
            cur[idx] = v
            rec(idx + 1, rem - v * w)
    rec(0, target)
    return res


def enumerate_profiles(ROWS, CAPS):
    EXT_ROWS = ROWS + [[0, -1] + [0] * 13]
    EXT_CAPS = CAPS + [0]
    best_basis = None
    for basis in itertools.combinations(range(19), 15):
        B = [EXT_ROWS[r] for r in basis]
        Binv = gauss_jordan_inv(B)
        if Binv is None:
            continue
        y = [sum(Binv[i][j] for i in range(15)) for j in range(15)]
        if all(v >= 0 for v in y):
            obj = sum(y[j] * EXT_CAPS[basis[j]] for j in range(15))
            nzero = sum(1 for v in y if v == 0)
            key = (obj, nzero)
            if best_basis is None or key < best_basis[0]:
                best_basis = (key, obj, basis, y, Binv)
    _, obj, basis, y, Binv = best_basis
    assert obj == Fraction(24783, 14)
    assert basis == (0, 1, 2, 4, 5, 7, 8, 9, 10, 11, 14, 15, 16, 17, 18)
    D = math.lcm(*(v.denominator for v in y))
    yi = [int(v * D) for v in y]
    assert D == 1680
    assert yi == [1680, 300, 840, 634, 94, 576, 116, 288, 240, 334,
                  252, 60, 97, 109, 300]
    rhs_D = sum(yi[j] * EXT_CAPS[basis[j]] for j in range(15))
    assert rhs_D == 2973960
    slack_budget = rhs_D - D * 1769
    assert slack_budget == 2040
    assert all(v > 0 for v in yi)
    pos_weights = [(j, yi[j]) for j in range(15)]
    pos_weights.sort(key=lambda t: -t[1])
    x_base = [sum(Binv[i][j] * EXT_CAPS[basis[j]] for j in range(15))
              for i in range(15)]
    sols = enum_weighted_sum(pos_weights, slack_budget)
    assert len(sols) == 7765
    fresh = set()
    for sp in sols:
        x = list(x_base)
        for k, (j, _) in enumerate(pos_weights):
            val = sp[k]
            if val:
                for i in range(15):
                    x[i] -= Binv[i][j] * val
        if all(v.denominator == 1 and v >= 0 for v in x):
            xi = tuple(int(v) for v in x)
            if (sum(xi) == 1769 and
                    all(sum(ROWS[r][t] * xi[t] for t in range(15)) <= CAPS[r]
                        for r in range(18))):
                fresh.add(xi)
    profiles = sorted(fresh)
    assert len(profiles) == 4398 and len(set(profiles)) == 4398
    txt = "\n".join(json.dumps(list(x), separators=(",", ":"))
                    for x in profiles) + "\n"
    assert hashlib.sha256(txt.encode()).hexdigest() == EXPECTED_PROFILES_SHA256
    x14 = [x[14] for x in profiles]
    assert min(x14) == 26 and max(x14) == 31
    assert sum(1 for v in x14 if v == 26) == 52
    for x in profiles:
        assert sum(x) == 1769 and all(v >= 0 for v in x)
    print("[2] exact rational GJ basis + 7,765 allocations -> 4,398 profiles "
          "(x14 in [26,31], 52 with x14=26) OK", flush=True)
    return profiles


# ---------------------------------------------------------------------------
# 3. Orbit decompositions from raw multisets
# ---------------------------------------------------------------------------

def perm_from_cycles(cycles, k=11):
    g = list(range(k))
    for cyc in cycles:
        for i in range(len(cyc)):
            g[cyc[i]] = cyc[(i + 1) % len(cyc)]
    return g


def act_word(g, w):
    out = [0] * 11
    for i, v in enumerate(w):
        out[g[i]] = v
    return tuple(out)


def orbit_of(g, w):
    o = [w]
    v = act_word(g, w)
    while v != w:
        o.append(v)
        v = act_word(g, v)
    return o


def build_orbits(world, cycles, p):
    W7, W6 = world["W7"], world["W6"]
    W7P, W6P = world["W7P"], world["W6P"]
    W7I, W6I, W7SH = world["W7I"], world["W6I"], world["W7SH"]
    ROWS, CAPS = world["ROWS"], world["CAPS"]
    g = perm_from_cycles(cycles)
    # Verify exact order p
    cur = list(range(11))
    for step in range(1, p + 1):
        cur = [g[cur[i]] for i in range(11)]
        if step < p:
            assert cur != list(range(11))
        else:
            assert cur == list(range(11))

    sh_orb_of = {}
    sh_orbits = []
    for zi, z in enumerate(W6):
        if zi in sh_orb_of:
            continue
        o = orbit_of(g, z)
        sid = len(sh_orbits)
        sh_orbits.append(o)
        for u in o:
            sh_orb_of[W6I[u]] = sid
    sh_is_fixed = [len(o) == 1 for o in sh_orbits]
    stype = [W6P[W6I[o[0]]] for o in sh_orbits]
    assert all(len(o) in (1, p) for o in sh_orbits)
    Fcap = [sum(1 for i, o in enumerate(sh_orbits)
                if len(o) == 1 and stype[i] == q) for q in range(11)]
    Ffree = [sum(1 for i, o in enumerate(sh_orbits)
                 if len(o) == p and stype[i] == q) for q in range(11)]
    assert all(Fcap[q] + p * Ffree[q] == CAPS[q] for q in range(11))

    seen7 = set()
    fixed_w = []
    free_all = []
    for wi, w in enumerate(W7):
        if wi in seen7:
            continue
        o = orbit_of(g, w)
        for u in o:
            seen7.add(W7I[u])
        if len(o) == 1:
            assert act_word(g, w) == w
            fixed_w.append(w)
        else:
            assert len(o) == p
            free_all.append(o)

    fixed_data = []
    for w in fixed_w:
        sh = set(W7SH[W7I[w]])
        cov = frozenset(sh_orb_of[zi] for zi in sh)
        assert len(sh) == sum(len(sh_orbits[so]) for so in cov)
        fcv = [0] * 11
        for so in cov:
            if len(sh_orbits[so]) == 1:
                fcv[stype[so]] += 1
        fixed_data.append({
            "w": w, "p": W7P[W7I[w]], "cov": cov, "raw": sh, "fcv": fcv,
        })
    fcap_ptype = [sum(1 for d in fixed_data if d["p"] == t) for t in range(15)]
    bytype_f = [[] for _ in range(15)]
    for u, d in enumerate(fixed_data):
        bytype_f[d["p"]].append(u + 1)

    adm = []
    self_col = 0
    free_type_count = [0] * 15
    touched_fixed_by_adm = 0
    for o in free_all:
        free_type_count[W7P[W7I[o[0]]]] += 1
        allsh = set()
        bad = False
        for u in o:
            for zi in W7SH[W7I[u]]:
                if zi in allsh:
                    bad = True
                    break
                allsh.add(zi)
            if bad:
                break
        if bad:
            self_col += 1
            continue
        for zi in allsh:
            if sh_is_fixed[sh_orb_of[zi]]:
                touched_fixed_by_adm += 1
        cov = frozenset(sh_orb_of[zi] for zi in W7SH[W7I[o[0]]])
        assert len(allsh) == p * len(cov)
        pt = W7P[W7I[o[0]]]
        assert all(W7P[W7I[u]] == pt for u in o)
        adm.append({"o": o, "p": pt, "cov": cov, "raw": allsh})
    assert touched_fixed_by_adm == 0
    A = [sum(1 for d in adm if d["p"] == t) for t in range(15)]
    return {
        "g": g, "p": p, "fixed_data": fixed_data, "fixed_w": fixed_w,
        "free_all": free_all, "adm": adm, "self_col": self_col,
        "free_type_count": free_type_count,
        "sh_orbits": sh_orbits, "stype": stype,
        "sh_is_fixed": sh_is_fixed, "sh_orb_of": sh_orb_of,
        "Fcap": Fcap, "Ffree": Ffree, "fcap_ptype": fcap_ptype, "A": A,
        "N": len(fixed_data), "M": len(adm), "touched_fixed_by_adm": 0,
        "bytype_f": bytype_f,
    }


def mod_p_survivors(profiles, p, D, ROWS):
    surv = []
    fcap_ptype, A = D["fcap_ptype"], D["A"]
    Fcap, Ffree = D["Fcap"], D["Ffree"]
    for idx, x in enumerate(profiles):
        ok = True
        for t in range(15):
            lo = max(0, x[t] - p * A[t])
            hi = min(fcap_ptype[t], x[t])
            if lo > hi:
                ok = False
                break
            v = lo + ((x[t] - lo) % p)
            if v > hi:
                ok = False
                break
        if not ok:
            continue
        for q in range(11):
            line = sum(ROWS[q][t] * x[t] for t in range(15))
            lo = max(0, line - p * Ffree[q])
            hi = min(Fcap[q], line)
            if lo > hi:
                ok = False
                break
            v = lo + ((line - lo) % p)
            if v > hi:
                ok = False
                break
        if ok:
            surv.append(idx)
    return surv


# ---------------------------------------------------------------------------
# 4. Pure-Python sequential counter (byte-equivalent to pysat 1.9 seqcounter)
# ---------------------------------------------------------------------------

def seqcounter_build(lits, k, top):
    lits = list(lits)
    n = len(lits)
    top = max([top] + [abs(l) for l in lits])
    if k < 0:
        raise ValueError("negative bound")
    if k == 0:
        return [[-l] for l in lits], top, {}
    if k >= n:
        return [], top, {}
    if k >= n - 1:
        return [[-l for l in lits]], top, {}
    var_id = {}
    nxt = top
    def getvar(sym):
        nonlocal nxt
        if sym not in var_id:
            nxt += 1
            var_id[sym] = nxt
        return var_id[sym]
    clauses = []
    for b in range(1, n - k + 1):
        for c in range(1, k + 1):
            i = b + c - 1
            cl = [-lits[i - 1]]
            if c > 1:
                cl.append(-getvar((i - 1, c - 1)))
            cl.append(getvar((i, c)))
            clauses.append(cl)
            if b <= n - k - 1:
                clauses.append([-getvar((i, c)), getvar((i + 1, c))])
        clauses.append([-lits[b + k - 1], -getvar((b + k - 1, k))])
    return clauses, nxt, var_id


def encode_atleast(lits, bound, top):
    n = len(lits)
    k = n - bound
    neg = [-l for l in lits]
    cl, nv, var_id = seqcounter_build(neg, k, top)
    return cl, nv, {"lits": list(lits), "bound": bound, "k": k,
                    "neg": neg, "var_id": var_id, "top": top}


def fill_atleast_aux(meta, base_assign, nv):
    lits, bound, top = meta["lits"], meta["bound"], meta["top"]
    n = len(lits)
    k = n - bound
    out = {v: b for v, b in base_assign.items()}
    if k <= 0 or k >= n - 1:
        return out
    neg = meta["neg"]
    var_id = meta["var_id"]
    truth = []
    for lit in neg:
        v = abs(lit)
        b = base_assign[v]
        truth.append(b if lit > 0 else (not b))
    prefix = [0]
    for t in truth:
        prefix.append(prefix[-1] + (1 if t else 0))
    for (i, c), vid in var_id.items():
        out[vid] = (prefix[i] >= c)
    assert max(out) <= nv
    return out


def lit_true(lit, assign):
    v = assign[abs(lit)]
    if v is None:
        raise AssertionError("unassigned variable in CNF evaluation")
    return v if lit > 0 else (not v)


def check_model(clauses, assign):
    for cl in clauses:
        ok = False
        for l in cl:
            if lit_true(l, assign):
                ok = True
                break
        if not ok:
            return False
    return True


def unit_prop_conflict(clauses, nv, fixed):
    """Sound unit-propagation test: returns True iff conflict is derived."""
    occ = {}
    for ci, cl in enumerate(clauses):
        for l in cl:
            occ.setdefault(l, []).append(ci)
    sat = [False] * len(clauses)
    rem = [len(cl) for cl in clauses]
    val = [None] * (nv + 1)
    queue = collections.deque()
    def assign_lit(l):
        v = abs(l)
        b = (l > 0)
        if val[v] is not None:
            return val[v] == b
        val[v] = b
        queue.append(l)
        return True
    for v, b in fixed.items():
        if not assign_lit(v if b else -v):
            return True
    for ci, cl in enumerate(clauses):
        if rem[ci] == 0:
            return True
    while queue:
        l = queue.popleft()
        for ci in occ.get(l, ()):
            if not sat[ci]:
                sat[ci] = True
        for ci in occ.get(-l, ()):
            if sat[ci]:
                continue
            rem[ci] -= 1
            if rem[ci] == 0:
                return True
            if rem[ci] == 1:
                cl = clauses[ci]
                un = None
                for x in cl:
                    if val[abs(x)] is None:
                        un = x
                        break
                if un is None:
                    return True
                if not assign_lit(un):
                    return True
    return False


# ---------------------------------------------------------------------------
# 5. Circuit encoder (C_7 fixed-profile CNFs) + model construction
# ---------------------------------------------------------------------------

class Circuit:
    def __init__(self, top):
        self.nv = top
        self.clauses = []
        self.defs = {}
        self.groups = []

    def newvar(self):
        self.nv += 1
        return self.nv

    def add_clause(self, *cl):
        self.clauses.append(list(cl))

    def xor(self, a, b):
        assert a is not None and b is not None
        z = self.newvar()
        self.add_clause(a, b, -z)
        self.add_clause(-a, -b, -z)
        self.add_clause(a, -b, z)
        self.add_clause(-a, b, z)
        self.defs[z] = ("xor", a, b)
        return z

    def and_(self, a, b):
        assert a is not None and b is not None
        z = self.newvar()
        self.add_clause(-a, -b, z)
        self.add_clause(a, -z)
        self.add_clause(b, -z)
        self.defs[z] = ("and", a, b)
        return z

    def or_(self, a, b):
        assert a is not None and b is not None
        z = self.newvar()
        self.add_clause(a, b, -z)
        self.add_clause(-a, z)
        self.add_clause(-b, z)
        self.defs[z] = ("or", a, b)
        return z

    def half_adder(self, a, b):
        return self.xor(a, b), self.and_(a, b)

    def full_adder(self, a, b, cin):
        s1, c1 = self.half_adder(a, b)
        s2, c2 = self.half_adder(s1, cin)
        return s2, self.or_(c1, c2)

    def add_bits(self, A, B):
        m = max(len(A), len(B))
        out = []
        carry = None
        for i in range(m):
            a = A[i] if i < len(A) else None
            b = B[i] if i < len(B) else None
            if a is None and b is None:
                raise AssertionError("Unexpected (None, None) in add_bits")
            elif a is None:
                a, b = b, None
            if b is None:
                if carry is None:
                    out.append(a)
                else:
                    s, c = self.half_adder(a, carry)
                    out.append(s)
                    carry = c
            else:
                if carry is None:
                    s, c = self.half_adder(a, b)
                    out.append(s)
                    carry = c
                else:
                    s, c = self.full_adder(a, b, carry)
                    out.append(s)
                    carry = c
        if carry is not None:
            out.append(carry)
        return out

    def add_many(self, lits):
        if not lits:
            return []
        bits = [[l] for l in lits]
        while len(bits) > 1:
            nxt = []
            for i in range(0, len(bits), 2):
                if i + 1 < len(bits):
                    nxt.append(self.add_bits(bits[i], bits[i + 1]))
                else:
                    nxt.append(bits[i])
            bits = nxt
        assert all(x is not None for x in bits[0])
        return bits[0]

    @staticmethod
    def const_bits(k):
        assert k >= 0
        out = []
        while k:
            out.append(bool(k & 1))
            k >>= 1
        return out

    def add_weighted_membership(self, lits_w, allowed):
        arr = []
        for lit, w in lits_w:
            arr.extend([lit] * w)
        bits = self.add_many(arr)
        sels = []
        for v in allowed:
            sv = self.newvar()
            sels.append(sv)
            vb = self.const_bits(v)
            m = max(len(bits), len(vb))
            for i in range(m):
                b = bits[i] if i < len(bits) else None
                kv = vb[i] if i < len(vb) else False
                if b is None:
                    if kv:
                        self.add_clause(-sv)
                else:
                    if kv:
                        self.add_clause(-sv, b)
                    else:
                        self.add_clause(-sv, -b)
        self.add_clause(*sels)
        self.groups.append((sels, list(allowed), bits))
        return sels

    def model(self, base_assign):
        val = [None] * (self.nv + 1)
        for v, b in base_assign.items():
            val[v] = b
        for z in sorted(self.defs):
            op, a, b = self.defs[z]
            va, vb = lit_true(a, val), lit_true(b, val)
            if op == "xor":
                val[z] = (va != vb)
            elif op == "and":
                val[z] = (va and vb)
            elif op == "or":
                val[z] = (va or vb)
            else:
                raise AssertionError(op)
        for sels, allowed, bits in self.groups:
            bitvals = [lit_true(b, val) for b in bits]
            chosen = None
            for v, sv in zip(allowed, sels):
                vb = self.const_bits(v)
                m = max(len(bitvals), len(vb))
                ok = True
                for i in range(m):
                    actual = bitvals[i] if i < len(bitvals) else False
                    expect = vb[i] if i < len(vb) else False
                    if actual != expect:
                        ok = False
                        break
                if ok:
                    chosen = sv
                    break
            assert chosen is not None, "no membership selector matches bits"
            for sv in sels:
                val[sv] = (sv == chosen)
        assert all(x is not None for x in val[1:]), "unassigned aux in model"
        return val


def build_c7_fixed_cnf(x, D, world):
    ROWS, CAPS = world["ROWS"], world["CAPS"]
    N = D["N"]
    A = D["A"]
    bytype_f = D["bytype_f"]
    fixed_data = D["fixed_data"]
    Fcap = D["Fcap"]
    C = Circuit(N)
    # Fixed-word pairwise shadow conflicts (deterministic clause multiset)
    cover_fixed = collections.defaultdict(list)
    for u, d in enumerate(fixed_data):
        for s in d["cov"]:
            cover_fixed[s].append(u + 1)
    for s in sorted(cover_fixed):
        lst = sorted(cover_fixed[s])
        for a in range(len(lst)):
            for b in range(a + 1, len(lst)):
                C.add_clause(-lst[a], -lst[b])
    # Per-type fixed membership
    for t in range(15):
        fvars = bytype_f[t]
        fcap = len(fvars)
        at = A[t]
        vals = [fv for fv in range(min(fcap, x[t]) + 1)
                if (x[t] - fv) % 7 == 0 and (x[t] - fv) // 7 <= at]
        if fvars:
            C.add_weighted_membership([(u, 1) for u in fvars], vals)
        else:
            if 0 not in vals:
                C.add_clause()
    # Fixed-shadow coverage membership
    s_sl = [CAPS[q] - sum(ROWS[q][t] * x[t] for t in range(15))
            for q in range(11)]
    for q in range(11):
        Fq = Fcap[q]
        L = max(0, Fq - s_sl[q])
        target = (Fq - s_sl[q]) % 7
        allowed = [v for v in range(L, Fq + 1) if v % 7 == target]
        lw = [(u + 1, fixed_data[u]["fcv"][q])
              for u in range(N) if fixed_data[u]["fcv"][q]]
        if lw:
            C.add_weighted_membership(lw, allowed)
        else:
            if 0 not in allowed:
                C.add_clause()
    return C.clauses, C.nv, C


# ---------------------------------------------------------------------------
# 6. Clique x_14 encoders (C_5, C_3(3^1,1^8), C_2(2,1^9))
# ---------------------------------------------------------------------------

def encode_clique_x14(raw_sets, bound):
    n = len(raw_sets)
    edges = []
    for i in range(n):
        si = raw_sets[i]
        for j in range(i + 1, n):
            if si & raw_sets[j]:
                edges.append((i, j))
    clauses = [[-(i + 1), -(j + 1)] for i, j in edges]
    lits = list(range(1, n + 1))
    card_cl, nv, meta = encode_atleast(lits, bound, n)
    clauses += card_cl
    return clauses, nv, {"edges": edges, "n": n, "bound": bound, "card": meta}


# ---------------------------------------------------------------------------
# Main verification driver
# ---------------------------------------------------------------------------

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--mini-drat", required=True)
    args = ap.parse_args()
    t_start = time.time()
    mini_drat = os.path.abspath(args.mini_drat)
    assert os.path.exists(mini_drat)

    world = build_world()
    ROWS, CAPS = world["ROWS"], world["CAPS"]
    verify_dual(ROWS, CAPS, world)
    profiles = enumerate_profiles(ROWS, CAPS)
    P = profiles

    # --- Orbit decompositions and exact expected counts ---
    targets = [
        ("p11_c11", 11, [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]],
         dict(fixedW=0, free=1768, adm=1763, selfCol=5, fixedSh=0, freeSh=728,
              survivors=0,
              fcap=[0] * 15,
              A=[1, 10, 10, 45, 10, 90, 120, 45, 45, 360, 210, 120, 420, 252, 25],
              Fcap=[0] * 11,
              Ffree=[1, 10, 10, 45, 5, 90, 120, 15, 180, 210, 42])),
        ("p5_5e2_1", 5, [[0, 1, 2, 3, 4], [5, 6, 7, 8, 9]],
         dict(fixedW=3, free=3889, adm=3865, selfCol=24, fixedSh=3, freeSh=1601,
              survivors=0,
              fcap=[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0],
              A=[2, 20, 22, 95, 22, 198, 260, 99, 99, 792, 460, 264, 920, 552, 60],
              Fcap=[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2],
              Ffree=[2, 22, 22, 99, 11, 198, 264, 33, 396, 462, 92])),
        ("p5_5_1e6", 5, [[0, 1, 2, 3, 4]],
         dict(fixedW=813, free=3727, adm=2445, selfCol=1282, fixedSh=468,
              freeSh=1508, survivors=0,
              fcap=[6, 30, 30, 60, 30, 120, 60, 60, 60, 180, 30, 60, 60, 12, 15],
              A=[1, 10, 16, 45, 16, 144, 120, 72, 87, 576, 210, 232, 670, 246, 0],
              Fcap=[6, 30, 30, 60, 15, 120, 60, 20, 90, 30, 7],
              Ffree=[1, 16, 16, 87, 8, 174, 252, 29, 378, 456, 91])),
        ("p7_7_1e4", 7, [[0, 1, 2, 3, 4, 5, 6]],
         dict(fixedW=121, free=2761, adm=2310, selfCol=451, fixedSh=84,
              freeSh=1132, survivors=494,
              fcap=[4, 12, 12, 12, 12, 24, 4, 12, 12, 12, 0, 4, 0, 0, 1],
              A=[1, 10, 14, 45, 14, 126, 128, 63, 69, 504, 242, 184, 600, 300, 10],
              Fcap=[4, 12, 12, 12, 6, 24, 4, 4, 6, 0, 0],
              Ffree=[1, 14, 14, 69, 7, 138, 188, 23, 282, 330, 66])),
        ("p3_3_1e8", 3, [[0, 1, 2]],
         dict(fixedW=3770, free=5226, adm=2561, selfCol=2665, fixedSh=1837,
              freeSh=2057, survivors=None,
              fcap=[8, 56, 56, 168, 56, 336, 288, 168, 168, 840, 336, 288, 588,
                    336, 78],
              A=[1, 10, 18, 45, 18, 162, 120, 81, 108, 640, 210, 280, 672, 196, 0],
              Fcap=[8, 56, 56, 168, 28, 336, 288, 57, 420, 336, 84],
              Ffree=[1, 18, 18, 109, 9, 218, 344, 36, 520, 658, 126])),
        ("p2_2_1e9", 2, [[0, 1]],
         dict(fixedW=7896, free=5776, adm=2232, selfCol=3544, fixedSh=3544,
              freeSh=2232, survivors=4398,
              fcap=[9, 72, 72, 261, 72, 504, 576, 261, 261, 1584, 882, 576,
                    1596, 1008, 162],
              A=[1, 10, 19, 45, 18, 162, 120, 81, 108, 576, 210, 252, 504, 126, 0],
              Fcap=[9, 72, 72, 261, 37, 504, 576, 93, 828, 882, 210],
              Ffree=[1, 19, 19, 117, 9, 243, 372, 36, 576, 714, 126])),
        ("p2_2e2_1e7", 2, [[0, 1], [2, 3]],
         dict(fixedW=2920, free=8264, adm=5400, selfCol=2864, fixedSh=1432,
              freeSh=3288, survivors=4398,
              fcap=[7, 42, 42, 119, 42, 210, 224, 119, 119, 504, 322, 224, 504,
                    364, 78],
              A=[2, 20, 34, 104, 32, 292, 324, 144, 174, 1180, 630, 420, 1330,
                 672, 42],
              Fcap=[7, 42, 42, 119, 23, 210, 224, 49, 296, 322, 98],
              Ffree=[2, 34, 34, 188, 16, 390, 548, 58, 842, 994, 182])),
    ]
    Ds = {}
    for name, p, cycles, exp in targets:
        D = build_orbits(world, cycles, p)
        Ds[name] = D
        assert D["N"] == exp["fixedW"]
        assert len(D["free_all"]) == exp["free"]
        assert D["M"] == exp["adm"]
        assert D["self_col"] == exp["selfCol"]
        assert sum(D["Fcap"]) == exp["fixedSh"]
        assert sum(D["Ffree"]) == exp["freeSh"]
        assert D["fcap_ptype"] == exp["fcap"]
        assert D["A"] == exp["A"]
        assert D["Fcap"] == exp["Fcap"]
        assert D["Ffree"] == exp["Ffree"]
        assert D["touched_fixed_by_adm"] == 0
        surv = mod_p_survivors(P, p, D, ROWS)
        if exp["survivors"] is not None:
            assert len(surv) == exp["survivors"]
        D["surv_idx"] = surv
        print(f"[3] {name}: fixedW={D['N']} free={len(D['free_all'])} "
              f"adm={D['M']} selfCol={D['self_col']} fixedSh={sum(D['Fcap'])} "
              f"freeSh={sum(D['Ffree'])} touchFixed=0 mod{ p }surv={len(surv)}",
              flush=True)

    # --- Elementary prime obstructions ---
    D11 = Ds["p11_c11"]
    assert D11["N"] == 0 and 1769 % 11 == 9
    assert len(Ds["p11_c11"]["surv_idx"]) == 0
    D5 = Ds["p5_5e2_1"]
    fixed5 = set(D5["fixed_w"])
    assert len(fixed5) == 3 and fixed5 == {
        (0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7),
        (0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 2),
        (1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 2),
    }
    assert 1769 % 5 == 4 and len(D5["surv_idx"]) == 0
    print("[4] C11(11): 0 fixed words, 1769=9 mod 11; "
          "C5(5^2,1): exactly 3 fixed words, 1769=4 mod 5, 0/4398 survivors",
          flush=True)

    # --- C5(5,1^6) type-14 L(K6) structure ---
    D5b = Ds["p5_5_1e6"]
    fixed14_5 = [d for d in D5b["fixed_data"] if d["p"] == 14]
    assert len(fixed14_5) == 15 and D5b["A"][14] == 0
    assert D5b["free_type_count"][14] == (330 - 15) // 5 == 63
    edges5 = []
    for i in range(15):
        w = fixed14_5[i]["w"]
        assert w[:5] == (1, 1, 1, 1, 1)
        supp = tuple(k for k in range(5, 11) if w[k] == 1)
        assert len(supp) == 2
        for j in range(i + 1, 15):
            wj = fixed14_5[j]["w"]
            suppj = tuple(k for k in range(5, 11) if wj[k] == 1)
            coll = bool(fixed14_5[i]["raw"] & fixed14_5[j]["raw"])
            assert coll == bool(set(supp) & set(suppj))
            if coll:
                edges5.append((i, j))
    assert len(edges5) == 60
    # max matching in K6 is 3 (check no 4-pair independent set in L(K6))
    supp5 = [set(k for k in range(5, 11) if d["w"][k] == 1) for d in fixed14_5]
    for S in itertools.combinations(range(15), 4):
        assert not all(not (supp5[i] & supp5[j])
                       for i, j in itertools.combinations(S, 2))
    # explicit matching of size 3
    m3 = [i for i, d in enumerate(fixed14_5)
          if (d["w"][5] + d["w"][6] == 2) or (d["w"][7] + d["w"][8] == 2)
          or (d["w"][9] + d["w"][10] == 2)]
    assert len(m3) == 3
    assert all(not (fixed14_5[i]["raw"] & fixed14_5[j]["raw"])
               for i, j in itertools.combinations(m3, 2))
    print("[5] C5(5,1^6): A14=0, 15 fixed type-14 words = L(K6), alpha=3; "
          "all profiles x14>=26 -> |C|<=1750", flush=True)

    # --- C3(3^1,1^8) type-14 structure ---
    D31 = Ds["p3_3_1e8"]
    fixed14_b = [d for d in D31["fixed_data"] if d["p"] == 14]
    assert len(fixed14_b) == 78 and D31["A"][14] == 0
    assert D31["free_type_count"][14] == (330 - 78) // 3 == 84
    b_c0 = [d for d in fixed14_b if d["w"][0] == 0]
    b_c1 = [d for d in fixed14_b if d["w"][0] == 1]
    assert len(b_c0) == 8 and len(b_c1) == 70
    for i in range(8):
        for j in range(i + 1, 8):
            assert b_c0[i]["raw"] & b_c0[j]["raw"]
    for d0 in b_c0:
        for d1 in b_c1:
            assert not (d0["raw"] & d1["raw"])
    for i in range(70):
        si = {k for k in range(3, 11) if b_c1[i]["w"][k] == 1}
        assert len(si) == 4
        for j in range(i + 1, 70):
            sj = {k for k in range(3, 11) if b_c1[j]["w"][k] == 1}
            coll = bool(b_c1[i]["raw"] & b_c1[j]["raw"])
            assert coll == (len(si & sj) == 3)
    edges_b = sum(1 for i in range(78) for j in range(i + 1, 78)
                  if fixed14_b[i]["raw"] & fixed14_b[j]["raw"])
    assert edges_b == 588
    # explicit 15-set: 1 c0=0 + 14 affine planes of F2^3
    def dot(x, y):
        return bin(x & y).count("1") % 2
    planes = set()
    for a in range(1, 8):
        for b in (0, 1):
            planes.add(frozenset(x for x in range(8) if dot(a, x) == b))
    assert len(planes) == 14
    plane_words = []
    for pset in sorted(planes, key=lambda z: sorted(z)):
        w = [0] * 11
        w[0] = w[1] = w[2] = 1
        for k in range(8):
            if k in pset:
                w[3 + k] = 1
        plane_words.append(tuple(w))
    code15 = [b_c0[0]["w"]] + plane_words
    idx_map_b = {d["w"]: i for i, d in enumerate(fixed14_b)}
    sel15 = sorted(idx_map_b[w] for w in code15)
    assert len(sel15) == 15
    raw_sh15 = set()
    for i in sel15:
        w = fixed14_b[i]["w"]
        assert act_word(D31["g"], w) == w
        assert not (fixed14_b[i]["raw"] & raw_sh15)
        raw_sh15 |= set(fixed14_b[i]["raw"])
    assert len(raw_sh15) == 105
    print("[6] C3(3^1,1^8): A14=0, 78 fixed type-14 = K8 + J(8,4), "
          "alpha<=15 (tight witness), edges=588; all profiles x14>=26 -> "
          "|C|<=1760", flush=True)

    # --- C2(2,1^9) type-14 structure + explicit 22-set ---
    D21 = Ds["p2_2_1e9"]
    fixed14_2 = [d for d in D21["fixed_data"] if d["p"] == 14]
    assert len(fixed14_2) == 162 and D21["A"][14] == 0
    assert D21["free_type_count"][14] == (330 - 162) // 2 == 84
    blk0 = [i for i, d in enumerate(fixed14_2)
            if d["w"][0] == 0 and d["w"][1] == 0]
    blk1 = [i for i, d in enumerate(fixed14_2)
            if d["w"][0] == 1 and d["w"][1] == 1]
    assert len(blk0) == 36 and len(blk1) == 126
    edges2 = []
    cross = 0
    for i in range(162):
        for j in range(i + 1, 162):
            if fixed14_2[i]["raw"] & fixed14_2[j]["raw"]:
                edges2.append((i, j))
                if (i in set(blk0)) != (j in set(blk0)):
                    cross += 1
    assert len(edges2) == 1512 and cross == 0
    # block-0 is L(K9): conflict iff complement 2-subsets intersect
    blk0_edges = sum(1 for i, j in edges2 if i < 36 and j < 36)
    assert blk0_edges == 9 * math.comb(8, 2) == 252
    # explicit size-22 witness: 4 blk0 (matching on 2..10) + 18 blk1
    four_subsets = [
        (0, 1, 2, 7), (0, 1, 3, 8), (0, 1, 4, 5), (0, 2, 4, 8),
        (0, 2, 5, 6), (0, 3, 4, 6), (0, 3, 5, 7), (0, 6, 7, 8),
        (1, 2, 3, 6), (1, 2, 5, 8), (1, 3, 4, 7), (1, 4, 6, 8),
        (1, 5, 6, 7), (2, 3, 4, 5), (2, 3, 7, 8), (2, 4, 6, 7),
        (3, 5, 6, 8), (4, 5, 7, 8),
    ]
    for i in range(18):
        for j in range(i + 1, 18):
            assert len(set(four_subsets[i]) & set(four_subsets[j])) <= 2
    # block0 words: complement of matching edges in symbols {2..10}
    matching = [(0, 1), (2, 3), (4, 5), (6, 7)]  # indices in 0..8 -> symbols 2..10
    def blk0_word(edge):
        w = [0] * 11
        for k in range(9):
            if k not in edge:
                w[2 + k] = 1
        return tuple(w)
    def blk1_word(comp4):
        w = [0] * 11
        w[0] = w[1] = 1
        for k in range(9):
            if k not in comp4:
                w[2 + k] = 1
        return tuple(w)
    sel22_words = [blk0_word(e) for e in matching] + [blk1_word(fs) for fs in four_subsets]
    idx_map_2 = {d["w"]: i for i, d in enumerate(fixed14_2)}
    sel22 = sorted(idx_map_2[w] for w in sel22_words)
    assert len(sel22) == 22
    assert sum(1 for i in sel22 if i in set(blk0)) == 4
    assert sum(1 for i in sel22 if i in set(blk1)) == 18
    raw_sh22 = set()
    for i in sel22:
        w = fixed14_2[i]["w"]
        assert act_word(D21["g"], w) == w
        assert not (fixed14_2[i]["raw"] & raw_sh22)
        raw_sh22 |= set(fixed14_2[i]["raw"])
    assert len(raw_sh22) == 154
    for i in range(162):
        if i not in set(sel22):
            assert fixed14_2[i]["raw"] & raw_sh22
    print("[7] C2(2,1^9): A14=0, 162 fixed type-14 = 36+126, edges=1512; "
          "tight raw-verified size-22 witness; all profiles x14>=26 -> |C|<=1766",
          flush=True)

    # --- W_1768 and Aut(W_1768) ~= C_10 ---
    W7, W6, W7I = world["W7"], world["W6"], world["W7I"]
    W1768 = [w for w in W7 if sum(i * w[i] for i in range(11)) % 11 == 0]
    assert len(W1768) == 1768
    W1768_set = set(W1768)
    sh_all = set()
    sh_count = 0
    for w in W1768:
        sh = world["W7SH"][W7I[w]]
        sh_count += len(sh)
        for zi in sh:
            assert zi not in sh_all
            sh_all.add(zi)
    assert sh_count == 8008 and len(sh_all) == 8008
    # all 10 affine automorphisms i -> a*i mod 11
    aut_perms = []
    for a in range(1, 11):
        perm = tuple((a * i) % 11 for i in range(11))
        for i in range(11):
            assert perm[perm[i]] == (a * a * i) % 11
        assert all(act_word(perm, w) in W1768_set for w in W1768)
        aut_perms.append(perm)
    assert len(set(aut_perms)) == 10
    # structural uniqueness: unique type-(7) word at symbol 0; 10 type-(4,3)
    # words whose supports are exactly directed edges i -> 6i (a 10-cycle)
    t7 = [w for w in W1768 if word_type(w) == (7,)]
    t43 = [w for w in W1768 if word_type(w) == (4, 3)]
    assert t7 == [(7,) + (0,) * 10]
    assert len(t43) == 10
    edges43 = set()
    for w in t43:
        supp = [i for i in range(11) if w[i] > 0]
        assert len(supp) == 2
        a, b = supp
        ca, cb = w[a], w[b]
        # directed relation: multiplicity-4 symbol a maps to multiplicity-3 symbol b
        assert ca, cb in (3, 4)
        if ca == 3:
            a, b = b, a
        edges43.add((a, b))
    assert edges43 == {(i, (6 * i) % 11) for i in range(1, 11)}
    # orbit of 1 under i -> 6i has size 10
    orb6 = []
    x = 1
    for _ in range(10):
        orb6.append(x)
        x = (6 * x) % 11
    assert sorted(orb6) == list(range(1, 11))
    def cycle_type(perm):
        seen = set()
        cs = []
        for i in range(11):
            if i in seen:
                continue
            ln = 0
            j = i
            while j not in seen:
                seen.add(j)
                j = perm[j]
                ln += 1
            cs.append(ln)
        return tuple(sorted(cs, reverse=True))
    # order-5 element i -> 3i mod 11 has cycle type 5^2 1
    p5w = tuple((3 * i) % 11 for i in range(11))
    p2w = tuple((10 * i) % 11 for i in range(11))
    assert cycle_type(p5w) == (5, 5, 1)
    assert cycle_type(p2w) == (2, 2, 2, 2, 2, 1)
    assert all(act_word(p5w, w) in W1768_set for w in W1768)
    assert all(act_word(p2w, w) in W1768_set for w in W1768)
    assert sum(1 for i in range(11) if (3 * i) % 11 == i) == 1
    # The conjugate C5(5^2,1) automorphism i -> 3i mod 11 has exactly 3 fixed
    # words in W_7, and all 3 lie in W_1768 (consistent with 1768 == 3 mod 5).
    fixed_p5w = [w for w in W7 if act_word(p5w, w) == w]
    assert len(fixed_p5w) == 3
    assert all(w in W1768_set for w in fixed_p5w)
    # Order-2 element i -> -i mod 11 (cycle type 2^5 1) fixes W_1768 too.
    fixed_p2w = [w for w in W7 if act_word(p2w, w) == w]
    assert len(fixed_p2w) == 56
    assert all(w in W1768_set for w in fixed_p2w)
    print("[8] W_1768: 1-perfect (8008 disjoint shadows); Aut(W_1768)~=C10 "
          "(10 affine maps i->a*i mod 11); invariant under C5(5^2,1) and "
          "C2(2^5,1)", flush=True)

    # --- Load manifest and extract proofs ---
    manifest = json.load(open(os.path.join(ROOT, "certs", "manifest.json")))
    assert manifest["profiles_sha256"] == EXPECTED_PROFILES_SHA256
    tmpdir = tempfile.mkdtemp(prefix="aut_obstructions_")
    proofs_dir = os.path.join(tmpdir, "proofs")
    os.makedirs(proofs_dir)
    with tarfile.open(os.path.join(ROOT, "certs", "drat_proofs.tar.xz"),
                      "r:xz") as tf:
        for m in tf.getmembers():
            if not m.isfile():
                continue
            name = os.path.basename(m.name)
            if name.startswith("._"):
                continue
            assert re.fullmatch(r"[A-Za-z0-9_.-]+", name), name
            data = tf.extractfile(m).read()
            with open(os.path.join(proofs_dir, name), "wb") as f:
                f.write(data)
    proof_files = [f for f in os.listdir(proofs_dir)
                   if f.endswith(".drat") and not f.startswith("._")]
    assert len(proof_files) == 494 + 3, len(proof_files)

    def verify_drat(cnf_path, drat_path, label):
        r = subprocess.run([mini_drat, cnf_path, drat_path],
                           capture_output=True, text=True)
        info = (r.stdout + r.stderr).strip()
        if (r.returncode != 0 or "MINI_DRAT_VERIFIED" not in info
                or "rat=0" not in info):
            raise AssertionError(f"mini_drat FAILED on {label}: {info}")
        m = re.search(r"steps=(\d+) rup=(\d+) rat=(\d+) del=(\d+)", info)
        if not m or int(m.group(3)) != 0:
            raise AssertionError(f"mini_drat bad summary on {label}: {info}")
        return int(m.group(1)), int(m.group(2)), int(m.group(4))

    # --- seqcounter truth-table audit (small sizes) ---
    for m in range(4, 9):
        lits = list(range(1, m + 1))
        for k in range(2, m - 1):
            cl, nv, meta = encode_atleast(lits, m - k, m)
            for mask in range(1 << m):
                base = {i + 1: bool((mask >> i) & 1) for i in range(m)}
                wt = bin(mask).count("1")
                if wt >= m - k:
                    full = fill_atleast_aux(meta, base, nv)
                    assert check_model(cl, full)
                else:
                    assert unit_prop_conflict(cl, nv, base)
    print("[9] pure-Python seqcounter exact on all truth tables m=4..8",
          flush=True)

    # --- C7 CNF rebuild, partition, DRAT verification ---
    D7 = Ds["p7_7_1e4"]
    p7_entries = manifest["p7"]["entries"]
    assert manifest["p7"]["count"] == len(p7_entries) == 494
    p7_by_profile = {tuple(e["profile"]): e for e in p7_entries}
    assert len(p7_by_profile) == 494
    assert set(p7_by_profile) <= set(P)
    used_p7 = set()
    nontriv = []
    triv = []
    p7_cnf_path = os.path.join(tmpdir, "p7.cnf")
    total_steps = total_rup = total_del = 0
    t_c7 = time.time()
    for idx, x in enumerate(P):
        cl, nv, _ = build_c7_fixed_cnf(x, D7, world)
        has_empty = any(len(c) == 0 for c in cl)
        if has_empty:
            triv.append(idx)
            assert x not in p7_by_profile
        else:
            nontriv.append(idx)
            assert x in p7_by_profile, f"nontrivial profile missing from manifest {idx}"
            e = p7_by_profile[x]
            assert e["idx"] not in used_p7
            used_p7.add(e["idx"])
            cha = hashlib.sha256(canonical_cnf_bytes(nv, cl)).hexdigest()
            assert cha == e["cnf_canonical_sha256"], f"C7 CNF hash mismatch {idx}"
            write_cnf(p7_cnf_path, nv, cl)
            drat = os.path.join(proofs_dir, f"p7_7_1e4_{e['idx']}.drat")
            assert sha256_file(drat) == e["proof_sha256"], f"proof sha {idx}"
            st, rup, dele = verify_drat(p7_cnf_path, drat, f"p7_{e['idx']}")
            assert st == e["steps"] and rup == e["rup"] and dele == e["del"]
            total_steps += st
            total_rup += rup
            total_del += dele
    assert len(nontriv) == 494 and len(triv) == 3904
    assert used_p7 == {e["idx"] for e in p7_entries}
    surv_profiles = {P[i] for i in D7["surv_idx"]}
    assert {P[i] for i in nontriv} == surv_profiles
    print(f"[10] C7(7,1^4): rebuilt 4,398 CNFs: 3,904 empty-clause trivial + "
          f"494 nontrivial; 494/494 canonical hashes + proof hashes + "
          f"mini_drat RUP-only (steps={total_steps}, rup={total_rup}, "
          f"rat=0, del={total_del}) in {time.time()-t_c7:.1f}s", flush=True)

    # --- C5(5,1^6) x14 CNF rebuild + DRAT + controls ---
    raw5 = [d["raw"] for d in fixed14_5]
    cl5, nv5, meta5 = encode_clique_x14(raw5, 4)
    e5 = manifest["p5_5_1e6_x14_b4"]
    assert nv5 == e5["cnf_nv"] == 59 and len(cl5) == e5["cnf_nclauses"] == 141
    assert hashlib.sha256(canonical_cnf_bytes(nv5, cl5)).hexdigest() == \
        e5["cnf_canonical_sha256"]
    p5_cnf = os.path.join(tmpdir, "p5.cnf")
    write_cnf(p5_cnf, nv5, cl5)
    drat5 = os.path.join(proofs_dir, "p5_5_1e6_x14_b4.drat")
    assert sha256_file(drat5) == e5["proof_sha256"]
    st5, rup5, del5 = verify_drat(p5_cnf, drat5, "p5_5_1e6_b4")
    assert (st5, rup5, del5) == (e5["steps"], e5["rup"], e5["del"])
    # Controls: planted size-3 matching; negative drop and colliding 4th
    base5 = {i + 1: (i in m3) for i in range(15)}
    cl5_pos, nv5p, meta5p = encode_clique_x14(raw5, 3)
    model5 = fill_atleast_aux(meta5p["card"], base5, nv5p)
    assert check_model(cl5_pos, model5)
    drop5 = dict(base5)
    drop5[m3[0] + 1] = False
    assert unit_prop_conflict(cl5_pos, nv5p, drop5)
    add5 = dict(base5)
    add5[next(i for i in range(15) if i not in m3) + 1] = True
    assert unit_prop_conflict(cl5_pos, nv5p, add5)
    assert unit_prop_conflict(cl5, nv5, base5)  # bound4 rejects 3-set
    assert unit_prop_conflict(cl5, nv5, add5)
    print(f"[11] C5(5,1^6) x14_b4: CNF hash match, mini_drat OK "
          f"(steps={st5}, rat=0); controls POS/DROP/ADD/BOUND4 PASS", flush=True)

    # --- C3(3^1,1^8) x14 CNF rebuild + DRAT + controls ---
    rawb = [d["raw"] for d in fixed14_b]
    clb, nvb, metab = encode_clique_x14(rawb, 16)
    eb = manifest["c3_31_1e8_x14_b16"]
    assert nvb == eb["cnf_nv"] == 1070 and len(clb) == eb["cnf_nclauses"] == 2526
    assert hashlib.sha256(canonical_cnf_bytes(nvb, clb)).hexdigest() == \
        eb["cnf_canonical_sha256"]
    cb_cnf = os.path.join(tmpdir, "c3_31.cnf")
    write_cnf(cb_cnf, nvb, clb)
    dratb = os.path.join(proofs_dir, "c3_31_1e8_x14_b16.drat")
    assert sha256_file(dratb) == eb["proof_sha256"]
    stb, rupb, delb = verify_drat(cb_cnf, dratb, "c3_31_b16")
    assert (stb, rupb, delb) == (eb["steps"], eb["rup"], eb["del"])
    baseb = {i + 1: (i in set(sel15)) for i in range(78)}
    clb_pos, nvbp, metabp = encode_clique_x14(rawb, 15)
    modelb = fill_atleast_aux(metabp["card"], baseb, nvbp)
    assert check_model(clb_pos, modelb)
    dropb = dict(baseb)
    dropb[sel15[0] + 1] = False
    assert unit_prop_conflict(clb_pos, nvbp, dropb)
    extra_b = next(i for i in range(78) if i not in set(sel15))
    addb = dict(baseb)
    addb[extra_b + 1] = True
    assert unit_prop_conflict(clb_pos, nvbp, addb)
    assert unit_prop_conflict(clb, nvb, baseb)
    assert unit_prop_conflict(clb, nvb, addb)
    assert fixed14_b[extra_b]["raw"] & raw_sh15
    print(f"[12] C3(3^1,1^8) x14_b16: CNF hash match, mini_drat OK "
          f"(steps={stb}, rat=0); controls POS/DROP/ADD/BOUND16 PASS", flush=True)

    # --- C2(2,1^9) x14 CNF rebuild + DRAT + controls ---
    raw2 = [d["raw"] for d in fixed14_2]
    cl2, nv2, meta2 = encode_clique_x14(raw2, 23)
    e2 = manifest["c2_2_1e9_x14_b23"]
    assert nv2 == e2["cnf_nv"] == 3359 and len(cl2) == e2["cnf_nclauses"] == 7790
    assert hashlib.sha256(canonical_cnf_bytes(nv2, cl2)).hexdigest() == \
        e2["cnf_canonical_sha256"]
    c2_cnf = os.path.join(tmpdir, "c2.cnf")
    write_cnf(c2_cnf, nv2, cl2)
    drat2 = os.path.join(proofs_dir, "c2_2_1e9_x14_b23.drat")
    assert sha256_file(drat2) == e2["proof_sha256"]
    st2, rup2, del2 = verify_drat(c2_cnf, drat2, "c2_2_1e9_b23")
    assert (st2, rup2, del2) == (e2["steps"], e2["rup"], e2["del"])
    base2 = {i + 1: (i in set(sel22)) for i in range(162)}
    cl2_pos, nv2p, meta2p = encode_clique_x14(raw2, 22)
    model2 = fill_atleast_aux(meta2p["card"], base2, nv2p)
    assert check_model(cl2_pos, model2)
    drop2 = dict(base2)
    drop2[sel22[0] + 1] = False
    assert unit_prop_conflict(cl2_pos, nv2p, drop2)
    extra2 = next(i for i in range(162) if i not in set(sel22))
    add2 = dict(base2)
    add2[extra2 + 1] = True
    assert unit_prop_conflict(cl2_pos, nv2p, add2)
    assert unit_prop_conflict(cl2, nv2, base2)
    assert unit_prop_conflict(cl2, nv2, add2)
    assert fixed14_2[extra2]["raw"] & raw_sh22
    print(f"[13] C2(2,1^9) x14_b23: CNF hash match, mini_drat OK "
          f"(steps={st2}, rat=0); controls POS(4+18=22)/DROP/ADD/BOUND23 PASS",
          flush=True)

    # --- C7 planted positive + corrupted negative controls ---
    import random
    rng = random.Random(42)
    order_f = list(range(D7["N"]))
    order_w = list(range(len(D7["adm"])))
    rng.shuffle(order_f)
    rng.shuffle(order_w)
    raw_used = set()
    sel_f = []
    sel_w = []
    raw_words = []
    for u in order_f:
        d = D7["fixed_data"][u]
        if not (d["raw"] & raw_used):
            sel_f.append(u)
            raw_used |= set(d["raw"])
            raw_words.append(d["w"])
    for j in order_w:
        d = D7["adm"][j]
        if not (d["raw"] & raw_used):
            sel_w.append(j)
            raw_used |= set(d["raw"])
            raw_words.extend(d["o"])
    assert len(raw_words) == len(set(raw_words)) == 1098
    assert len(sel_f) == 27 and len(sel_w) == 153
    raw_set = set(raw_words)
    assert all(act_word(D7["g"], w) in raw_set for w in raw_words)
    assert len(raw_used) == sum(len(world["W7SH"][W7I[w]]) for w in raw_words)
    x_plant = [0] * 15
    for w in raw_words:
        x_plant[world["W7P"][W7I[w]]] += 1
    assert sum(x_plant) == 1098
    cl7p, nv7p, C7p = build_c7_fixed_cnf(x_plant, D7, world)
    base7 = {u + 1: (u in set(sel_f)) for u in range(D7["N"])}
    model7 = C7p.model(base7)
    assert check_model(cl7p, model7)
    # Negative A: drop one planted fixed word
    drop7 = dict(base7)
    drop7[sel_f[0] + 1] = False
    assert unit_prop_conflict(cl7p, nv7p, drop7)
    # Negative B: add a colliding fixed word
    used_fixed_raw = set()
    for u in sel_f:
        used_fixed_raw |= D7["fixed_data"][u]["raw"]
    coll_u = next(u for u in range(D7["N"]) if u not in set(sel_f)
                  and (D7["fixed_data"][u]["raw"] & used_fixed_raw))
    add7 = dict(base7)
    add7[coll_u + 1] = True
    assert unit_prop_conflict(cl7p, nv7p, add7)
    # Negative C: wrong profile residue
    wrong_t = next(t for t in range(15) if x_plant[t] > 0)
    x_wrong = list(x_plant)
    x_wrong[wrong_t] += 1
    cl7w, nv7w, C7w = build_c7_fixed_cnf(x_wrong, D7, world)
    assert unit_prop_conflict(cl7w, nv7w, base7)
    print("[14] C7(7,1^4) planted raw code (1098=27 fixed + 153x7): "
          "POS model SAT; DROP/ADD-COLLIDE/WRONG-PROFILE UNSAT by unit prop",
          flush=True)

    print(f"VERIFY PASS ({time.time()-t_start:.1f}s): 4,398 profiles; "
          f"494/494 C7 + 3/3 x14 DRAT proofs RUP-only (rat=0); all controls OK",
          flush=True)


if __name__ == "__main__":
    main()
