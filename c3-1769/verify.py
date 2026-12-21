#!/usr/bin/env python3
"""
Independent, portable replay for the C3(3^3,1^2)-invariant M(11,7) != 1769
elimination (c3-1769).

Uses only the Python 3 standard library, the compiled portable C verifier
mini_drat (built by replay.sh from mini_drat.c), and the certificate archive
certs/proofs.tar.xz.  No pickles, no precompiled binaries, no external Python
packages.

The script:
  1. Rebuilds the raw multiset universe and C3(3^3,1^2) orbit structure.
  2. Re-derives all 18 global rows, capacities, and the 4,398 exact rational
     size-1769 profiles.
  3. Replays the reduction chain 4398 -> 74 -> 70 -> 8 -> 6 -> 11,520 -> 1,072.
  4. Verifies the 1,072 certificates cover every normalizer orbit exactly once.
  5. Rebuilds every core CNF from scratch (with a pure-Python sequential
     counter matching the stored CNF SHA-256 hashes), checks proof hashes, and
     verifies all 1,072 DRAT proofs with mini_drat.
  6. Runs planted positive controls on core_cnf exercising all five cardinality
     branches (k==0, k==1, k==len-1, k>=len, seqcounter), an exhaustive
     truth-table audit of the sequential counter, and a direct check that the
     published 1,768 witness is not C3-invariant.
"""
import argparse
import collections
import hashlib
import itertools
import json
import os
import subprocess
import sys
import tarfile
import tempfile
import time
from fractions import Fraction

ROOT = os.path.dirname(os.path.abspath(__file__))

PARTS7 = [
    (7,), (6, 1), (5, 2), (5, 1, 1), (4, 3), (4, 2, 1), (4, 1, 1, 1),
    (3, 3, 1), (3, 2, 2), (3, 2, 1, 1), (3, 1, 1, 1, 1),
    (2, 2, 2, 1), (2, 2, 1, 1, 1), (2, 1, 1, 1, 1, 1), (1, 1, 1, 1, 1, 1, 1),
]
PARTS6 = [
    (6,), (5, 1), (4, 2), (4, 1, 1), (3, 3), (3, 2, 1), (3, 1, 1, 1),
    (2, 2, 2), (2, 2, 1, 1), (2, 1, 1, 1, 1), (1, 1, 1, 1, 1, 1),
]
P7_IDX = {p: i for i, p in enumerate(PARTS7)}
P6_IDX = {p: i for i, p in enumerate(PARTS6)}
G_PERM = (1, 2, 0, 4, 5, 3, 7, 8, 6, 9, 10)


def apply_perm_word(w, perm):
    out = [0] * 11
    for i, val in enumerate(w):
        out[perm[i]] = val
    return tuple(out)


def multiset_type(w):
    return tuple(sorted((c for c in w if c > 0), reverse=True))


def gen_multisets(deg, q=11):
    res = []

    def rec(pos, rem, cur):
        if pos == q - 1:
            res.append(tuple(cur + [rem]))
            return
        for v in range(rem + 1):
            rec(pos + 1, rem - v, cur + [v])

    rec(0, deg, [])
    return res


def shadows_of(w):
    out = set()
    for i, c in enumerate(w):
        if c > 0:
            z = list(w)
            z[i] -= 1
            out.add(tuple(z))
    return frozenset(out)


def seqcounter_build(lits, k, top):
    """Pure-Python Sinz sequential counter, byte-identical to pysat 1.9's
    CardEnc.atmost(..., EncType.seqcounter)."""
    lits = list(lits)
    n = len(lits)
    top = max([top] + [abs(l) for l in lits])
    if k < 0:
        raise ValueError("negative bound")
    if k == 0:
        return [[-l] for l in lits], top, {}
    if k >= n:
        return [], 0, {}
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


def seqcounter_atmost(lits, k, top):
    cl, nv, _ = seqcounter_build(lits, k, top)
    return cl, nv


def seqcounter_fill_aux(lits, k, top, assign):
    """Extend a base assignment (dict var->bool) to the seqcounter auxiliaries."""
    lits = list(lits)
    n = len(lits)
    if k <= 0 or k >= n - 1:
        return assign
    _, _, var_id = seqcounter_build(lits, k, top)
    truth = []
    for lit in lits:
        b = assign[abs(lit)]
        truth.append(b if lit > 0 else (not b))
    out = dict(assign)
    for (i, c), vid in var_id.items():
        out[vid] = (sum(1 for t in truth[:i] if t) >= c)
    return out


def unit_prop_conflict(clauses, nv, fixed):
    val = [None] * (nv + 1)
    for v, b in fixed.items():
        val[v] = b
    changed = True
    while changed:
        changed = False
        for cl in clauses:
            sat = False
            unassigned = []
            for lit in cl:
                v = abs(lit)
                b = val[v]
                if b is not None and lit < 0:
                    b = not b
                if b is True:
                    sat = True
                    break
                if b is None:
                    unassigned.append(lit)
            if sat:
                continue
            if not unassigned:
                return True
            if len(unassigned) == 1:
                lit = unassigned[0]
                val[abs(lit)] = (lit > 0)
                changed = True
    return False


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--mini-drat", required=True, help="path to compiled mini_drat")
    ap.add_argument("--proofs-dir", default=None,
                    help="optional already-extracted DRAT directory")
    args = ap.parse_args()

    t_start = time.time()
    print("[1] rebuilding raw multiset universe and C3(3^3,1^2) orbits", flush=True)
    W7 = gen_multisets(7, 11)
    W6 = gen_multisets(6, 11)
    W5 = gen_multisets(5, 11)
    assert len(W7) == 19448 and len(W6) == 8008 and len(W5) == 3003

    sh_to_orb = {}
    sh_orbits = []
    for z in W6:
        if z in sh_to_orb:
            continue
        z1 = apply_perm_word(z, G_PERM)
        z2 = apply_perm_word(z1, G_PERM)
        assert apply_perm_word(z2, G_PERM) == z
        orb = (z,) if z1 == z else (z, z1, z2)
        idx = len(sh_orbits)
        sh_orbits.append(orb)
        for u in orb:
            sh_to_orb[u] = idx
    sh_orb_type = [P6_IDX[multiset_type(o[0])] for o in sh_orbits]
    fixed_sh_orbs = [i for i, o in enumerate(sh_orbits) if len(o) == 1]
    free_sh_orbs = [i for i, o in enumerate(sh_orbits) if len(o) == 3]
    assert len(fixed_sh_orbs) == 25 and len(free_sh_orbs) == 2661
    assert len(sh_orbits) == 2686
    Fcap = [sum(1 for i in fixed_sh_orbs if sh_orb_type[i] == q) for q in range(11)]
    caps6 = [sum(len(o) for i, o in enumerate(sh_orbits) if sh_orb_type[i] == q)
             for q in range(11)]

    w7_seen = set()
    fixed_words = []
    free_adm = []
    n_colliding = 0
    for w in W7:
        if w in w7_seen:
            continue
        w1 = apply_perm_word(w, G_PERM)
        w2 = apply_perm_word(w1, G_PERM)
        assert apply_perm_word(w2, G_PERM) == w
        if w1 == w:
            sh = shadows_of(w)
            cov = frozenset(sh_to_orb[z] for z in sh)
            union_sh = set()
            for so in cov:
                union_sh.update(sh_orbits[so])
            assert union_sh == sh
            fixed_words.append((w, P7_IDX[multiset_type(w)], cov))
            w7_seen.add(w)
        else:
            orb = (w, w1, w2)
            assert len(set(orb)) == 3
            w7_seen.update(orb)
            s0, s1, s2 = shadows_of(w), shadows_of(w1), shadows_of(w2)
            if (s0 & s1) or (s0 & s2) or (s1 & s2):
                n_colliding += 1
            else:
                cov = frozenset(sh_to_orb[z] for z in s0)
                assert len(cov) == len(s0)
                assert all(len(sh_orbits[so]) == 3 for so in cov)
                assert frozenset(sh_to_orb[z] for z in s1) == cov
                assert frozenset(sh_to_orb[z] for z in s2) == cov
                assert len(s0 | s1 | s2) == 3 * len(cov)
                free_adm.append((orb, P7_IDX[multiset_type(w)], cov))
    assert len(fixed_words) == 35
    assert len(free_adm) == 6351 and n_colliding == 120
    fcap_ptype = [sum(1 for _, p, _ in fixed_words if p == tp) for tp in range(15)]
    A3 = [sum(1 for _, p, _ in free_adm if p == tp) for tp in range(15)]
    assert A3 == [3, 30, 36, 153, 36, 324, 432, 162, 162, 1308, 756, 426,
                  1530, 894, 99]
    assert fcap_ptype == [2, 2, 2, 0, 2, 0, 6, 0, 0, 0, 6, 6, 3, 0, 6]

    nf_by_sh = collections.defaultdict(list)
    for j, (_, _, cov) in enumerate(free_adm):
        for so in cov:
            nf_by_sh[so].append(j)

    print("[2] deriving all 18 global rows/capacities and 4,398 profiles", flush=True)
    cnt7 = [0] * 15
    rows_raw = [[0] * 15 for _ in range(18)]
    for w in W7:
        p = P7_IDX[multiset_type(w)]
        cnt7[p] += 1
        for z in shadows_of(w):
            rows_raw[P6_IDX[multiset_type(z)]][p] += 1
    for q in range(11):
        for p in range(15):
            assert rows_raw[q][p] % cnt7[p] == 0
            rows_raw[q][p] //= cnt7[p]

    resid_specs = [
        (11, (4, 1), False, 5),
        (12, (3, 2), False, 5),
        (13, (3, 2), True, 4),
        (14, (2, 2, 1), False, 5),
    ]
    caps_raw = list(caps6) + [0] * 7
    for r_idx, r_type, outside_only, match_bound in resid_specs:
        q_list = [Q for Q in W5 if multiset_type(Q) == r_type]
        caps_raw[r_idx] = len(q_list) * match_bound
        for Q in q_list:
            for u in range(11):
                if outside_only and Q[u] > 0:
                    continue
                for v in range(u + 1, 11):
                    if outside_only and Q[v] > 0:
                        continue
                    w = list(Q)
                    w[u] += 1
                    w[v] += 1
                    p = P7_IDX[multiset_type(w)]
                    rows_raw[r_idx][p] += 1
        for p in range(15):
            assert rows_raw[r_idx][p] % cnt7[p] == 0
            rows_raw[r_idx][p] //= cnt7[p]

    ROLE_DEFS = [
        ("a", 6, (4, 1)), ("c", 9, (3, 2)), ("e", 9, (3, 1)),
        ("g", 10, (3, 1)), ("H", 7, (3, 3)), ("B", 3, (5, 1)),
        ("F", 5, (4, 2)), ("I", 8, (3, 2)), ("C", 2, (5, 2)),
        ("D", 4, (4, 3)), ("P", 5, (4, 1)),
    ]
    role_global_coeff = [[0] * 15 for _ in range(11)]
    for w in W7:
        p = P7_IDX[multiset_type(w)]
        for v_idx, (_, r_p, (m0, m1)) in enumerate(ROLE_DEFS):
            if p != r_p:
                continue
            c0 = w.count(m0)
            c1 = w.count(m1)
            pairs = c0 * (c0 - 1) if m0 == m1 else c0 * c1
            role_global_coeff[v_idx][p] += pairs
    for v_idx in range(11):
        for p in range(15):
            assert role_global_coeff[v_idx][p] % cnt7[p] == 0
            role_global_coeff[v_idx][p] //= cnt7[p]

    MARKED_INEQS = [
        (P6_IDX[(3, 3)], (3, 3), 1, [0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0]),
        (P6_IDX[(5, 1)], (5, 1), 1, [0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0]),
        (P6_IDX[(4, 2)], (4, 2), 1, [0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 0]),
        (P6_IDX[(4, 1, 1)], (4, 1), 9, [2, 0, 0, 0, 0, 1, 1, 0, 0, 0, 1]),
        (P6_IDX[(3, 2, 1)], (3, 2), 9, [0, 2, 0, 0, 1, 0, 1, 1, 0, 0, 0]),
        (P6_IDX[(3, 2, 1)], (3, 1), 9, [0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1]),
        (P6_IDX[(3, 1, 1, 1)], (3, 1), 36, [1, 1, 1, 3, 0, 0, 0, 0, 0, 0, 0]),
    ]
    for s_tp, (z0, z1), exp_cap, exp_coeffs in MARKED_INEQS:
        sh_set = {z for z in W6
                  if P6_IDX[multiset_type(z)] == s_tp and z[0] == z0 and z[1] == z1}
        assert len(sh_set) == exp_cap
        for v_idx, (vname, r_p, (m0, m1)) in enumerate(ROLE_DEFS):
            words_in_role = [w for w in W7
                             if P7_IDX[multiset_type(w)] == r_p and w[0] == m0 and w[1] == m1]
            assert words_in_role
            hit_counts = {len(shadows_of(w) & sh_set) for w in words_in_role}
            assert len(hit_counts) == 1
            assert next(iter(hit_counts)) == exp_coeffs[v_idx]

    sh_3111_at0 = {z for z in W6 if multiset_type(z) == (3, 1, 1, 1) and z[0] == 3}
    assert len(sh_3111_at0) == 120
    for tp_idx, expected_hit in [(6, 1), (9, 1), (10, 4)]:
        ws = [w for w in W7 if P7_IDX[multiset_type(w)] == tp_idx and w[0] == max(w)]
        assert {len(shadows_of(w) & sh_3111_at0) for w in ws} == {expected_hit}
    rows_raw[15] = [0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 3, 0, 0, 0, 0]
    caps_raw[15] = 1122
    L16_w = [1, 3, 1, 2, 2, 1, 2, 1, 1, 1, 0]
    rows_raw[16] = [sum(L16_w[v] * role_global_coeff[v][p] for v in range(11))
                    for p in range(15)]
    caps_raw[16] = 110 * 40
    rows_raw[17] = [sum(role_global_coeff[v][p] for v in range(11))
                    for p in range(15)]
    caps_raw[17] = 110 * 25
    assert rows_raw[16] == [0, 0, 1, 2, 1, 2, 3, 4, 2, 5, 8, 0, 0, 0, 0]
    assert rows_raw[17] == [0, 0, 1, 2, 1, 2, 3, 2, 2, 3, 4, 0, 0, 0, 0]
    assert caps_raw == [11, 110, 110, 495, 55, 990, 1320, 165, 1980, 2310,
                        462, 550, 550, 440, 2475, 1122, 4400, 2750]

    v_vec = [1680, 300, 840, 0, 634, 94, 0, 576, 116, 288, 240, 334, 0, 0,
             252, 60, 97, 109]
    for p in range(15):
        assert sum(v_vec[i] * rows_raw[i][p] for i in range(18)) == \
            1680 + (300 if p == 1 else 0)
    rhs_total = sum(v_vec[i] * caps_raw[i] for i in range(18))
    assert rhs_total == 2973960
    target_slack = rhs_total - 1680 * 1769
    assert target_slack == 2040
    pos_rows = [i for i in range(18) if v_vec[i] > 0]
    B = [rows_raw[i][:] for i in pos_rows] + [[1 if j == 1 else 0 for j in range(15)]]
    aug = [[Fraction(B[r][c]) for c in range(15)] +
           [Fraction(1 if r == c else 0) for c in range(15)] for r in range(15)]
    for col in range(15):
        piv = next(r for r in range(col, 15) if aug[r][col] != 0)
        aug[col], aug[piv] = aug[piv], aug[col]
        pv = aug[col][col]
        aug[col] = [val / pv for val in aug[col]]
        for r in range(15):
            if r != col and aug[r][col] != 0:
                fac = aug[r][col]
                aug[r] = [aug[r][c] - fac * aug[col][c] for c in range(30)]
    Binv = [row[15:] for row in aug]
    for r in range(15):
        for c in range(15):
            assert sum(Fraction(B[r][k]) * Binv[k][c] for k in range(15)) == \
                (1 if r == c else 0)

    costs = [v_vec[i] for i in pos_rows] + [300]

    def enum_allocs(idx, rem, cur):
        if idx == len(costs) - 1:
            if rem % costs[idx] == 0:
                yield cur + [rem // costs[idx]]
            return
        c = costs[idx]
        for q in range(rem // c + 1):
            yield from enum_allocs(idx + 1, rem - q * c, cur + [q])

    profiles_1769 = []
    n_alloc = 0
    for z in enum_allocs(0, target_slack, []):
        n_alloc += 1
        rhs = [Fraction(caps_raw[i] - z[k]) for k, i in enumerate(pos_rows)] + \
              [Fraction(z[-1])]
        xv = [sum(Binv[r][c] * rhs[c] for c in range(15)) for r in range(15)]
        if any(val.denominator != 1 or val < 0 for val in xv):
            continue
        x = tuple(int(val) for val in xv)
        assert sum(x) == 1769
        if all(sum(rows_raw[r][p] * x[p] for p in range(15)) <= caps_raw[r]
               for r in range(18)):
            profiles_1769.append(x)
    assert n_alloc == 7765
    assert len(profiles_1769) == len(set(profiles_1769)) == 4398
    profiles_1769.sort()

    print("[3] replaying 4398 -> 74 -> 70 -> 8 -> 6 -> 11520 -> 1072", flush=True)

    def type_feasible(x):
        for p in range(15):
            if not any((x[p] - fv) % 3 == 0 and (x[p] - fv) // 3 <= A3[p]
                       for fv in range(min(fcap_ptype[p], x[p]) + 1)):
                return False
        return True

    stage74 = [x for x in profiles_1769 if type_feasible(x)]
    assert len(stage74) == 74

    adj = [set() for _ in range(35)]
    for i in range(35):
        for j in range(i + 1, 35):
            if fixed_words[i][2] & fixed_words[j][2]:
                adj[i].add(j)
                adj[j].add(i)
    vis = set()
    comps = []
    for i in range(35):
        if i in vis:
            continue
        comp = []
        stack = [i]
        vis.add(i)
        while stack:
            u = stack.pop()
            comp.append(u)
            for nb in adj[u]:
                if nb not in vis:
                    vis.add(nb)
                    stack.append(nb)
        comps.append(sorted(comp))
    assert sorted(len(c) for c in comps) == [2, 2, 2, 2, 2, 2, 5, 5, 5, 8]

    def comp_indep_sigs(comp):
        m = len(comp)
        sigs = collections.Counter()

        def rec(k, chosen):
            if k == m:
                fv = [0] * 15
                cv = [0] * 11
                for u in chosen:
                    _, p, cov = fixed_words[u]
                    fv[p] += 1
                    for so in cov:
                        if len(sh_orbits[so]) == 1:
                            cv[sh_orb_type[so]] += 1
                sigs[tuple(fv) + tuple(cv)] += 1
                return
            rec(k + 1, chosen)
            u = comp[k]
            if all(v not in adj[u] for v in chosen):
                rec(k + 1, chosen + [u])

        rec(0, [])
        return sigs

    comp_tables = [comp_indep_sigs(c) for c in comps]
    all_sigs = {(0,) * 26: 1}
    for tab in comp_tables:
        nxt = collections.Counter()
        for a, ca in all_sigs.items():
            for b, cb in tab.items():
                nxt[tuple(a[k] + b[k] for k in range(26))] += ca * cb
        all_sigs = nxt
    assert len(all_sigs) == 31200
    assert sum(all_sigs.values()) == 88088715

    stage70_weak = []
    stage_exact_fixed = []
    for x in stage74:
        s = [caps_raw[q] - sum(rows_raw[q][p] * x[p] for p in range(15))
             for q in range(18)]
        used = [caps_raw[q] - s[q] for q in range(11)]
        ok_weak = False
        ok_exact = False
        for sig in all_sigs:
            fv, cv = sig[:15], sig[15:]
            if any(fv[p] > x[p] or (x[p] - fv[p]) % 3 != 0 or
                   (x[p] - fv[p]) // 3 > A3[p] for p in range(15)):
                continue
            if all(used[q] >= cv[q] and (used[q] - cv[q]) % 3 == 0
                   for q in range(11)):
                ok_weak = True
            if all(Fcap[q] >= cv[q] and s[q] >= (Fcap[q] - cv[q]) and
                   (s[q] - (Fcap[q] - cv[q])) % 3 == 0 for q in range(11)):
                ok_exact = True
                break
        if ok_weak:
            stage70_weak.append(x)
        if ok_exact:
            stage_exact_fixed.append(x)
    assert len(stage70_weak) == 70 and len(stage_exact_fixed) == 68
    P70 = [tuple(x) for x in json.load(
        open(os.path.join(ROOT, "profiles_C3_fixedshadow.json")))]
    assert len(P70) == 70 and len(set(P70)) == 70
    assert set(P70) == set(stage70_weak)

    byres = collections.defaultdict(set)
    n_states = 0
    max_vals = [0] * 5
    for H in range(2):
        for D in range(2):
            if H + D > 1:
                continue
            for B_ in range(2):
                for C_ in range(2):
                    if B_ + C_ > 1:
                        continue
                    for F in range(2):
                        if F + C_ + D > 1:
                            continue
                        for a in range(5):
                            for P in range(10):
                                if B_ + F + 2 * a + P > 9:
                                    continue
                                for c in range(5):
                                    for I in range(10):
                                        if F + H + I + 2 * c > 9:
                                            continue
                                        for e in range(10):
                                            if e + I + P > 9:
                                                continue
                                            for g in range(13):
                                                if a + c + e + 3 * g > 36:
                                                    continue
                                                Q = a + 2 * c + e + 2 * g + H + B_ + F + I + C_
                                                C0 = Q + F + C_ + D
                                                C1 = Q + B_ + C_
                                                L16 = a + 3 * c + e + 2 * g + 2 * H + B_ + 2 * F + I + C_ + D
                                                L17 = a + c + e + g + H + B_ + F + I + C_ + D + P
                                                vals = (Q, C0, C1, L16, L17)
                                                for k in range(5):
                                                    if vals[k] > max_vals[k]:
                                                        max_vals[k] = vals[k]
                                                sl = (35 - Q, 36 - C0, 36 - C1,
                                                      40 - L16, 25 - L17)
                                                assert min(sl) >= 0
                                                z = (a, c, e, g, H, B_, F, I, C_, D, P)
                                                byres[tuple(v % 3 for v in z)].add(sl)
                                                n_states += 1
    assert n_states == 389780
    assert max_vals == [35, 36, 36, 40, 25]

    pair_orbs = set()
    for i in range(11):
        for j in range(11):
            if i == j:
                continue
            o = ((i, j), (G_PERM[i], G_PERM[j]),
                 (G_PERM[G_PERM[i]], G_PERM[G_PERM[j]]))
            pair_orbs.add(frozenset(o))
    assert collections.Counter(len(o) for o in pair_orbs) == {3: 36, 1: 2}
    fixed_pairs = [next(iter(o)) for o in pair_orbs if len(o) == 1]
    assert set(fixed_pairs) == {(9, 10), (10, 9)}

    def survives_c3_parity(x):
        s = [caps_raw[j] - sum(rows_raw[j][p] * x[p] for p in range(15))
             for j in range(18)]
        R = tuple(sum(role_global_coeff[v][p] * x[p] for p in range(15))
                  for v in range(11))
        Q = R[0] + 2 * R[1] + R[2] + 2 * R[3] + R[4] + R[5] + R[6] + R[7] + R[8]
        C0 = Q + R[6] + R[8] + R[9]
        C1 = Q + R[5] + R[8]
        budgets = (110 * 35 - Q, 110 * 36 - C0, 110 * 36 - C1, s[16], s[17])
        if min(budgets) < 0:
            return False
        g_mod = tuple(v % 3 for v in R)
        h_req = (2 * g_mod[4]) % 3
        for r1, sls1 in byres.items():
            if r1[4] != h_req:
                continue
            r2 = tuple((g_mod[k] - r1[k]) % 3 for k in range(11))
            if r2[4] != h_req or r2 not in byres:
                continue
            f1 = [sl for sl in sls1 if all(sl[k] <= budgets[k] for k in range(5))]
            if not f1:
                continue
            f2 = [sl for sl in byres[r2]
                  if all(sl[k] <= budgets[k] for k in range(5))]
            if not f2:
                continue
            for aa in f1:
                for bb in f2:
                    if all(aa[k] + bb[k] <= budgets[k] and
                           (budgets[k] - aa[k] - bb[k]) % 3 == 0
                           for k in range(5)):
                        return True
        return False

    surv8_idx = [idx for idx, x in enumerate(P70) if survives_c3_parity(x)]
    assert surv8_idx == [15, 18, 19, 25, 31, 32, 38, 39]
    six_idx = [15, 18, 19, 32, 38, 39]

    # Exact independent sets per fixed-conflict component, with bitmasks.
    comp_isets = []
    for comp in comps:
        m = len(comp)
        res = []

        def rec(k, chosen, mask):
            if k == m:
                fv = [0] * 15
                cv = [0] * 11
                for u in chosen:
                    _, p, cov = fixed_words[u]
                    fv[p] += 1
                    for so in cov:
                        if len(sh_orbits[so]) == 1:
                            cv[sh_orb_type[so]] += 1
                res.append((tuple(fv) + tuple(cv), mask))
                return
            rec(k + 1, chosen, mask)
            u = comp[k]
            if all(v not in adj[u] for v in chosen):
                rec(k + 1, chosen + [u], mask | (1 << u))

        rec(0, [], 0)
        comp_isets.append(res)

    comp_by_sig = []
    for isets in comp_isets:
        d = collections.defaultdict(list)
        for sig, mask in isets:
            d[sig].append(mask)
        comp_by_sig.append(d)

    def enumerate_valid_fixed_masks(x):
        s = [caps_raw[q] - sum(rows_raw[q][p] * x[p] for p in range(15))
             for q in range(18)]
        allowed_fv = [
            {fv for fv in range(min(fcap_ptype[p], x[p]) + 1)
             if (x[p] - fv) % 3 == 0 and (x[p] - fv) // 3 <= A3[p]}
            for p in range(15)
        ]
        allowed_cv = [
            {cv for cv in range(Fcap[q] + 1)
             if (Fcap[q] - cv) <= s[q] and
             (s[q] - (Fcap[q] - cv)) % 3 == 0}
            for q in range(11)
        ]
        cur = {(0,) * 26: [0]}
        comp_max = []
        for d in comp_by_sig:
            mx = [max(sig[k] for sig in d) for k in range(26)]
            comp_max.append(mx)
        rem_max = [[0] * 26 for _ in range(len(comps) + 1)]
        for ci in range(len(comps) - 1, -1, -1):
            for k in range(26):
                rem_max[ci][k] = rem_max[ci + 1][k] + comp_max[ci][k]
        max_fv = [max(allowed_fv[p]) for p in range(15)]
        min_fv = [min(allowed_fv[p]) for p in range(15)]
        max_cv = [max(allowed_cv[q]) for q in range(11)]
        min_cv = [min(allowed_cv[q]) for q in range(11)]
        for ci, d in enumerate(comp_by_sig):
            nxt = collections.defaultdict(list)
            rm = rem_max[ci + 1]
            for sig_a, masks_a in cur.items():
                for sig_b, masks_b in d.items():
                    ns = tuple(sig_a[k] + sig_b[k] for k in range(26))
                    ok = True
                    for p in range(15):
                        if ns[p] > max_fv[p] or ns[p] + rm[p] < min_fv[p]:
                            ok = False
                            break
                    if not ok:
                        continue
                    for q in range(11):
                        v = ns[15 + q]
                        if v > max_cv[q] or v + rm[15 + q] < min_cv[q]:
                            ok = False
                            break
                    if not ok:
                        continue
                    out = nxt[ns]
                    for ma in masks_a:
                        for mb in masks_b:
                            out.append(ma | mb)
            cur = nxt
        valid = set()
        for sig, masks in cur.items():
            if all(sig[p] in allowed_fv[p] for p in range(15)) and \
               all(sig[15 + q] in allowed_cv[q] for q in range(11)):
                valid.update(masks)
        return valid

    valid_masks = {}
    for idx in surv8_idx:
        valid_masks[idx] = enumerate_valid_fixed_masks(P70[idx])
    assert len(valid_masks[25]) == 0 and len(valid_masks[31]) == 0
    exp_counts = {15: 2688, 18: 1920, 19: 1152, 32: 1920, 38: 1152, 39: 2688}
    assert {i: len(valid_masks[i]) for i in six_idx} == exp_counts
    assert sum(len(valid_masks[i]) for i in six_idx) == 11520

    # Full normalizer N_{S11}(<g>), order 648, built explicitly.
    CYCS = [(0, 1, 2), (3, 4, 5), (6, 7, 8)]
    normalizer = []
    g_inv = tuple(G_PERM[G_PERM[i]] for i in range(11))
    for cyc_perm in itertools.permutations(range(3)):
        for shifts in itertools.product(range(3), repeat=3):
            for inv_flag in (0, 1):
                for fix_perm in ((9, 10), (10, 9)):
                    p = [0] * 11
                    for ci in range(3):
                        src = CYCS[ci]
                        dst = CYCS[cyc_perm[ci]]
                        sh = shifts[ci]
                        for j in range(3):
                            dj = ((-j if inv_flag else j) + sh) % 3
                            p[src[j]] = dst[dj]
                    p[9], p[10] = fix_perm
                    p = tuple(p)
                    pinv = [0] * 11
                    for i, val in enumerate(p):
                        pinv[val] = i
                    conj = tuple(p[G_PERM[pinv[i]]] for i in range(11))
                    assert conj == G_PERM or conj == g_inv
                    normalizer.append(p)
    assert len(normalizer) == len(set(normalizer)) == 648
    fixed_set = {w for w, _, _ in fixed_words}
    w2fix = {w: u for u, (w, _, _) in enumerate(fixed_words)}
    for p in normalizer:
        for w, _, _ in fixed_words:
            assert apply_perm_word(w, p) in fixed_set

    # 7 generators of the normalizer, verified to generate all 648 elements.
    def cycle_perm(cyc, shift):
        p = list(range(11))
        c = CYCS[cyc]
        for j in range(3):
            p[c[j]] = c[(j + shift) % 3]
        return tuple(p)

    gens = [cycle_perm(0, 1), cycle_perm(1, 1), cycle_perm(2, 1)]
    p = list(range(11))
    for j in range(3):
        p[j] = 3 + j
        p[3 + j] = j
    gens.append(tuple(p))
    p = list(range(11))
    for j in range(3):
        p[3 + j] = 6 + j
        p[6 + j] = 3 + j
    gens.append(tuple(p))
    p = list(range(11))
    p[9], p[10] = 10, 9
    gens.append(tuple(p))
    p = list(range(11))
    for c in CYCS:
        p[c[1]], p[c[2]] = c[2], c[1]
    gens.append(tuple(p))
    grp = {tuple(range(11))}
    frontier = [tuple(range(11))]
    while frontier:
        a = frontier.pop()
        for gp in gens:
            b = tuple(gp[a[i]] for i in range(11))
            if b not in grp:
                grp.add(b)
                frontier.append(b)
    assert len(grp) == 648
    gen_maps = []
    for p in gens:
        gm = []
        for w, _, _ in fixed_words:
            wp = apply_perm_word(w, p)
            assert wp in w2fix
            gm.append(w2fix[wp])
        gen_maps.append(tuple(gm))

    orbit_id = {}
    orbit_counts = {}
    for idx in six_idx:
        valid = valid_masks[idx]
        par = {m: m for m in valid}

        def find(a):
            while par[a] != a:
                par[a] = par[par[a]]
                a = par[a]
            return a

        def union(a, b):
            ra, rb = find(a), find(b)
            if ra != rb:
                par[rb] = ra

        for gm in gen_maps:
            for mask in valid:
                img = 0
                m = mask
                while m:
                    lsb = m & -m
                    u = lsb.bit_length() - 1
                    m ^= lsb
                    img |= 1 << gm[u]
                assert img in valid
                union(mask, img)
        roots = {}
        oid_of = {}
        for mask in valid:
            r = find(mask)
            if r not in roots:
                roots[r] = len(roots)
            oid_of[mask] = roots[r]
        orbit_id[idx] = oid_of
        orbit_counts[idx] = len(roots)
    assert orbit_counts == {15: 264, 18: 168, 19: 104, 32: 168, 38: 104, 39: 264}
    assert sum(orbit_counts.values()) == 1072

    print("[4] verifying 1,072 certificate coverage of all normalizer orbits", flush=True)
    certs = [json.loads(line) for line in open(os.path.join(ROOT, "certs", "cores.jsonl"))]
    assert len(certs) == 1072
    seen_keys = set()
    seen_orbs = set()
    for c in certs:
        idx = c["idx"]
        ri = c["ri"]
        assert idx in six_idx
        assert (idx, ri) not in seen_keys
        seen_keys.add((idx, ri))
        subs = c["subs"]
        assert tuple(sorted(subs)) == tuple(subs) and len(subs) == len(set(subs))
        mask = 0
        for u in subs:
            assert 0 <= u < 35
            mask |= 1 << u
        assert mask in valid_masks[idx]
        oid = orbit_id[idx][mask]
        assert (idx, oid) not in seen_orbs
        seen_orbs.add((idx, oid))
    assert len(seen_orbs) == 1072
    print("    certs cover all 1,072 normalizer orbits exactly once", flush=True)

    # Data structures used by the core-CNF builder.
    def build_core_cnf(x, subs_indices, core_orig_set):
        fv = [0] * 15
        cv = [0] * 11
        covered = set()
        for u in subs_indices:
            _, p, cov = fixed_words[u]
            fv[p] += 1
            for so in cov:
                assert so not in covered
                covered.add(so)
                if len(sh_orbits[so]) == 1:
                    cv[sh_orb_type[so]] += 1
        n = [(x[p] - fv[p]) // 3 for p in range(15)]
        assert all((x[p] - fv[p]) % 3 == 0 and n[p] >= 0 for p in range(15))
        s = [caps6[q] - sum(rows_raw[q][p] * x[p] for p in range(15))
             for q in range(11)]
        ufix = [Fcap[q] - cv[q] for q in range(11)]
        assert all(ufix[q] >= 0 and s[q] >= ufix[q] and
                   (s[q] - ufix[q]) % 3 == 0 for q in range(11))
        hq = [(s[q] - ufix[q]) // 3 for q in range(11)]
        forb = set()
        for so in covered:
            forb.update(nf_by_sh[so])
        allowed = [j for j in range(len(free_adm))
                   if j not in forb and n[free_adm[j][1]] > 0]
        rem = [so for so in range(len(sh_orbits))
               if so not in covered and len(sh_orbits[so]) == 3]
        rem_idx = {so: k for k, so in enumerate(rem)}
        objs = [(free_adm[j][1], [rem_idx[so] for so in free_adm[j][2]], j)
                for j in allowed]
        for so in core_orig_set:
            assert len(sh_orbits[so]) == 3
            assert (so in rem_idx) or (so in covered)
        cs = sorted(rem_idx[so] for so in core_orig_set if so in rem_idx)
        cs_set = set(cs)
        by_sh = collections.defaultdict(list)
        for oi, (pp, cs2, j) in enumerate(objs):
            for s_ in cs2:
                if s_ in cs_set:
                    by_sh[s_].append(oi)
        used_objs = sorted({oi for s_ in cs for oi in by_sh[s_]})
        o2v = {oi: i + 1 for i, oi in enumerate(used_objs)}
        nxt = len(used_objs) + 1
        hvar = {}
        for s_ in cs:
            hvar[s_] = nxt
            nxt += 1
        base_vars = set(range(1, nxt))
        clauses = []
        for s_ in cs:
            covs = [o2v[oi] for oi in by_sh[s_]]
            for a in range(len(covs)):
                for b in range(a + 1, len(covs)):
                    clauses.append([-covs[a], -covs[b]])
            for v in covs:
                clauses.append([-hvar[s_], -v])
            clauses.append([hvar[s_]] + covs)
        used_aux_sets = []
        branch_counts = collections.Counter()
        seq_blocks = []
        for q in range(11):
            lits = [hvar[s_] for s_ in cs if sh_orb_type[rem[s_]] == q]
            k = hq[q]
            if not lits:
                continue
            if k == 0:
                branch_counts["k==0"] += 1
                for v in lits:
                    clauses.append([-v])
            elif k >= len(lits):
                branch_counts["k>=len"] += 1
            elif k == 1:
                branch_counts["k==1"] += 1
                for a in range(len(lits)):
                    for b in range(a + 1, len(lits)):
                        clauses.append([-lits[a], -lits[b]])
            elif k == len(lits) - 1:
                branch_counts["k==len-1"] += 1
                clauses.append([-v for v in lits])
            else:
                branch_counts["seqcounter"] += 1
                top_before = nxt - 1
                cnf_cl, nv2 = seqcounter_atmost(lits, k, top_before)
                block_vars = {abs(lit) for cl in cnf_cl for lit in cl}
                aux_vars = block_vars - set(lits)
                assert not (aux_vars & base_vars)
                assert all(v > top_before for v in aux_vars)
                for prev in used_aux_sets:
                    assert not (aux_vars & prev)
                used_aux_sets.append(aux_vars)
                clauses.extend(cnf_cl)
                seq_blocks.append((lits, k, top_before))
                nxt = max(nxt, nv2 + 1)
        nv = nxt - 1
        meta = dict(rem=rem, objs=objs, o2v=o2v, hvar=hvar, cs=cs, hq=hq,
                    n=n, allowed=allowed, used_objs=used_objs,
                    branch_counts=branch_counts, seq_blocks=seq_blocks,
                    nv=nv)
        return clauses, nv, cs, meta

    def to_dimacs(clauses, nv):
        out = ["p cnf %d %d\n" % (nv, len(clauses))]
        for cl in clauses:
            out.append(" ".join(map(str, cl)) + " 0\n")
        return "".join(out)

    def eval_cnf(clauses, meta, chosen_set, used_so):
        assign = {}
        for oi in meta["used_objs"]:
            _, _, j = meta["objs"][oi]
            assign[meta["o2v"][oi]] = (j in chosen_set)
        for s_ in meta["cs"]:
            so = meta["rem"][s_]
            assign[meta["hvar"][s_]] = (so not in used_so)
        for lits, k, top in meta["seq_blocks"]:
            assign = seqcounter_fill_aux(lits, k, top, assign)
        for cl in clauses:
            ok = False
            for lit in cl:
                v = abs(lit)
                if v not in assign:
                    raise AssertionError("unassigned variable in clause")
                b = assign[v]
                if lit < 0:
                    b = not b
                if b:
                    ok = True
                    break
            if not ok:
                return False
        return True

    print("[5] planted positive control on core_cnf (all 5 cardinality branches)", flush=True)
    q0_free = [so for so, o in enumerate(sh_orbits)
               if len(o) == 3 and sh_orb_type[so] == 0]
    q4_free = [so for so, o in enumerate(sh_orbits)
               if len(o) == 3 and sh_orb_type[so] == 4]
    q2_free = [so for so, o in enumerate(sh_orbits)
               if len(o) == 3 and sh_orb_type[so] == 2]
    q1_free = [so for so, o in enumerate(sh_orbits)
               if len(o) == 3 and sh_orb_type[so] == 1]
    chosen_o_d = []
    used_so_d = set()

    def pick_cover(so):
        for j in nf_by_sh[so]:
            if not (free_adm[j][2] & used_so_d):
                chosen_o_d.append(j)
                used_so_d.update(free_adm[j][2])
                return True
        return False

    for so in q0_free:
        if so not in used_so_d:
            assert pick_cover(so)
    for so in q4_free:
        if sum(1 for s in q4_free if s not in used_so_d) <= 3:
            break
        if so not in used_so_d:
            assert pick_cover(so)
    for so in q2_free:
        if sum(1 for s in q2_free if s not in used_so_d) <= 1:
            break
        if so not in used_so_d:
            assert pick_cover(so)
    x_d = [0] * 15
    for j in chosen_o_d:
        x_d[free_adm[j][1]] += 3
    hq_d = [sum(1 for so, o in enumerate(sh_orbits)
                if len(o) == 3 and sh_orb_type[so] == q and so not in used_so_d)
            for q in range(11)]
    chosen_o_d_set = set(chosen_o_d)
    cs_d = set(q0_free) | set(q4_free) | set(q2_free) | set(q1_free[:5])
    cl_d, nv_d, cs_d_sorted, meta_d = build_core_cnf(x_d, [], cs_d)
    assert meta_d["hq"] == hq_d
    assert eval_cnf(cl_d, meta_d, chosen_o_d_set, used_so_d)
    branches = collections.Counter(meta_d["branch_counts"])
    # Second core to exercise k == len-1 specifically.
    cs_d2 = set(q4_free[:hq_d[4] + 1])
    cl_d2, nv_d2, cs_d2_sorted, meta_d2 = build_core_cnf(x_d, [], cs_d2)
    assert eval_cnf(cl_d2, meta_d2, chosen_o_d_set, used_so_d)
    branches.update(meta_d2["branch_counts"])
    for key in ("k==0", "k==1", "k==len-1", "k>=len", "seqcounter"):
        assert branches[key] > 0, (key, branches)
    # Negative control: flipping a hole variable of a covered shadow must fail.
    neg_ok = False
    for s_ in meta_d["cs"]:
        if meta_d["rem"][s_] in used_so_d:
            assign_bad = {}
            for oi in meta_d["used_objs"]:
                _, _, j = meta_d["objs"][oi]
                assign_bad[meta_d["o2v"][oi]] = (j in chosen_o_d_set)
            for s2 in meta_d["cs"]:
                so = meta_d["rem"][s2]
                assign_bad[meta_d["hvar"][s2]] = True if s2 == s_ else (so not in used_so_d)
            for lits, k, top in meta_d["seq_blocks"]:
                assign_bad = seqcounter_fill_aux(lits, k, top, assign_bad)
            neg_ok = not all(
                any((assign_bad[abs(lit)] if lit > 0 else not assign_bad[abs(lit)])
                    for lit in cl)
                for cl in cl_d)
            break
    assert neg_ok
    print("    dense planted C3 code (%d free orbits = %d words); branches=%s; "
          "witness accepted, corrupted witness rejected" %
          (len(chosen_o_d), 3 * len(chosen_o_d),
           dict(sorted(branches.items()))), flush=True)

    print("[6] exhaustive truth-table audit of pure-Python seqcounter", flush=True)
    for m in range(4, 11):
        lits = list(range(1, m + 1))
        for k in range(2, m - 1):
            cl, nv = seqcounter_atmost(lits, k, m)
            for mask in range(1 << m):
                base = {i + 1: bool((mask >> i) & 1) for i in range(m)}
                wt = bin(mask).count("1")
                if wt <= k:
                    full = seqcounter_fill_aux(lits, k, m, base)
                    assert all(
                        any(full[abs(lit)] if lit > 0 else not full[abs(lit)]
                            for lit in cl)
                        for cl in cl)
                else:
                    assert unit_prop_conflict(cl, nv, base)
    print("    seqcounter matches exact cardinality on all 2^m assignments, "
          "m=4..10, 2<=k<=m-2", flush=True)

    print("[7] direct witness check: W_1768 is not C3-invariant", flush=True)
    W1768 = [w for w in W7 if sum(i * w[i] for i in range(11)) % 11 == 0]
    assert len(W1768) == 1768
    sh_all = set()
    for w in W1768:
        sh_all |= shadows_of(w)
    assert len(sh_all) == 8008
    W1768_set = set(W1768)
    fixed_g = sum(1 for w in W1768
                  if apply_perm_word(w, G_PERM) in W1768_set)
    assert fixed_g == 184
    for a in range(1, 11):
        p = tuple((a * i) % 11 for i in range(11))
        assert all(apply_perm_word(w, p) in W1768_set for w in W1768)
    print("    |W_1768|=1768, shadows=8008, g-fixed words=184/1768; "
          "10 affine automorphisms i->a*i mod 11 present (Aut ~= C_10)", flush=True)

    print("[8] rebuilding core CNFs and verifying 1,072/1,072 DRAT proofs", flush=True)
    tmpdir = tempfile.mkdtemp(prefix="c3_1769_")
    try:
        if args.proofs_dir is not None:
            proofs_dir = args.proofs_dir
        else:
            proofs_dir = os.path.join(tmpdir, "proofs")
            os.makedirs(proofs_dir)
            with tarfile.open(os.path.join(ROOT, "certs", "proofs.tar.xz"),
                              "r:xz") as tf:
                tf.extractall(proofs_dir)
            entries = os.listdir(proofs_dir)
            if len(entries) == 1 and os.path.isdir(
                    os.path.join(proofs_dir, entries[0])):
                proofs_dir = os.path.join(proofs_dir, entries[0])
        proof_files = {f for f in os.listdir(proofs_dir)
                       if f.endswith(".drat") and not f.startswith("._")}
        assert len(proof_files) == 1072
        cnf_path = os.path.join(tmpdir, "core.cnf")
        ok_cnt = 0
        total_rup = 0
        total_rat = 0
        total_del = 0
        t0 = time.time()
        for c in certs:
            idx, ri = c["idx"], c["ri"]
            x = P70[idx]
            cl, nv, cs, meta = build_core_cnf(x, c["subs"], set(c["core_orig"]))
            if cs != c["core_rem"]:
                raise AssertionError("core_rem mismatch at %d_%d" % (idx, ri))
            if nv != c["nv"] or len(cl) != c["nclauses"]:
                raise AssertionError("shape mismatch at %d_%d" % (idx, ri))
            cnf_str = to_dimacs(cl, nv)
            if hashlib.sha256(cnf_str.encode()).hexdigest() != c["cnf_sha256"]:
                raise AssertionError("cnf sha256 mismatch at %d_%d" % (idx, ri))
            proof_name = "%d_%d.drat" % (idx, ri)
            assert proof_name in proof_files
            with open(os.path.join(proofs_dir, proof_name), "rb") as f:
                pb = f.read()
            if hashlib.sha256(pb).hexdigest() != c["proof_sha256"]:
                raise AssertionError("proof sha256 mismatch at %d_%d" % (idx, ri))
            with open(cnf_path, "w") as f:
                f.write(cnf_str)
            drat_path = os.path.join(proofs_dir, proof_name)
            r = subprocess.run([args.mini_drat, cnf_path, drat_path],
                               capture_output=True, text=True, timeout=120)
            if r.returncode != 0 or "MINI_DRAT_VERIFIED" not in r.stdout:
                raise AssertionError(
                    "mini_drat failed at %d_%d: rc=%d out=%s err=%s" %
                    (idx, ri, r.returncode, r.stdout[-200:], r.stderr[-200:]))
            for tok in r.stdout.split():
                if tok.startswith("rup="):
                    total_rup += int(tok[4:])
                elif tok.startswith("rat="):
                    total_rat += int(tok[4:])
                elif tok.startswith("del="):
                    total_del += int(tok[4:])
            ok_cnt += 1
            if ok_cnt % 200 == 0 or ok_cnt == 1072:
                print("    verified %d/1072 (elapsed %.1fs)" %
                      (ok_cnt, time.time() - t0), flush=True)
        assert ok_cnt == 1072
        assert total_rat == 0
        assert total_rup == 1089196, total_rup
        print("    all 1,072 core CNFs rebuilt with matching SHA-256; "
              "mini_drat verified 1,072/1,072 (RUP=%d, RAT=%d, deletions=%d)" %
              (total_rup, total_rat, total_del), flush=True)
    finally:
        import shutil
        shutil.rmtree(tmpdir, ignore_errors=True)

    print("VERIFY_PY_PASS (%.1fs)" % (time.time() - t_start), flush=True)


if __name__ == "__main__":
    main()
