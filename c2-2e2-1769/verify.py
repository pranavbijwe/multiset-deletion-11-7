#!/usr/bin/env python3
"""
Standalone zero-pickle stdlib-only replay for the C_2(2^2,1^7)-invariant
M(11,7) = 1769 elimination.

Everything is rebuilt from raw multisets W_7 / W_6 / W_5:
  (a) 18 global rows/caps and all 4,398 size-1,769 profiles (exact rational
      Gauss-Jordan): 4,346 with x14 >= 27 and 52 with x14 = 26;
  (b) C_2(2^2,1^7) orbits: 2,920 fixed words, 5,400 admissible free 2-orbits,
      2,864 colliding, 1,432 fixed shadows, 3,288 free shadow orbits;
  (c) byte-for-byte rebuild of x14_le26.cnf and all 52 profile_*.cnf files,
      SHA-256 checked against certs/manifest.json, extraction of all 53
      trimmed pure-RUP DRAT proofs from the archive, and verification of every
      proof with the freshly compiled mini_drat (rat == 0 on all 53);
  (d) independent dense planted positive control (456 words, raw shadows
      pairwise disjoint) plus corrupted negative controls on BOTH the
      x14_le26 weighted-IS encoder and the full_hole2 profile encoder.
"""
import argparse
import array
import collections
import hashlib
import json
import os
import random
import re
import subprocess
import sys
import tarfile
import tempfile
import time
from fractions import Fraction
from itertools import combinations

HERE = os.path.dirname(os.path.abspath(__file__))

PARTS7 = [
    (7,), (6, 1), (5, 2), (5, 1, 1), (4, 3), (4, 2, 1), (4, 1, 1, 1),
    (3, 3, 1), (3, 2, 2), (3, 2, 1, 1), (3, 1, 1, 1, 1), (2, 2, 2, 1),
    (2, 2, 1, 1, 1), (2, 1, 1, 1, 1, 1), (1, 1, 1, 1, 1, 1, 1),
]
PARTS6 = [
    (6,), (5, 1), (4, 2), (4, 1, 1), (3, 3), (3, 2, 1), (3, 1, 1, 1),
    (2, 2, 2), (2, 2, 1, 1), (2, 1, 1, 1, 1), (1, 1, 1, 1, 1, 1),
]
P7I = {p: i for i, p in enumerate(PARTS7)}
P6I = {p: i for i, p in enumerate(PARTS6)}
ACT_G = (1, 0, 3, 2, 4, 5, 6, 7, 8, 9, 10)


def sha256_file(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def gen_multisets(degree, n_sym=11):
    out = []

    def rec(idx, rem, cur):
        if idx == n_sym - 1:
            out.append(tuple(cur + [rem]))
            return
        for v in range(rem + 1):
            rec(idx + 1, rem - v, cur + [v])

    rec(0, degree, [])
    return out


def ptype(w):
    return tuple(sorted((v for v in w if v > 0), reverse=True))


def shadows_of(w):
    res = []
    for i, v in enumerate(w):
        if v > 0:
            z = list(w)
            z[i] -= 1
            res.append(tuple(z))
    return res


def act_g(w):
    out = [0] * 11
    for i, v in enumerate(w):
        out[ACT_G[i]] = v
    return tuple(out)


# ============================================================================
# (a) Raw 18 global rows/caps and exact rational profile enumeration
# ============================================================================


def invert_fraction_matrix(A):
    n = len(A)
    aug = [list(A[i]) + [Fraction(1 if i == j else 0) for j in range(n)] for i in range(n)]
    for col in range(n):
        piv = next(r for r in range(col, n) if aug[r][col] != 0)
        aug[col], aug[piv] = aug[piv], aug[col]
        invp = Fraction(1, aug[col][col])
        aug[col] = [v * invp for v in aug[col]]
        for r in range(n):
            if r != col and aug[r][col] != 0:
                f = aug[r][col]
                aug[r] = [aug[r][c] - f * aug[col][c] for c in range(2 * n)]
    inv = [row[n:] for row in aug]
    for i in range(n):
        for j in range(n):
            s = sum(A[i][k] * inv[k][j] for k in range(n))
            assert s == (1 if i == j else 0)
    return inv


def derive_rows_caps_and_profiles():
    W7 = gen_multisets(7, 11)
    W6 = gen_multisets(6, 11)
    W5 = gen_multisets(5, 11)
    assert (len(W7), len(W6), len(W5)) == (19448, 8008, 3003)

    cnt7 = [0] * 15
    hits6 = [[0] * 15 for _ in range(11)]
    for w in W7:
        p = P7I[ptype(w)]
        cnt7[p] += 1
        for z in shadows_of(w):
            hits6[P6I[ptype(z)]][p] += 1
    ROWS = []
    for q in range(11):
        row = []
        for p in range(15):
            assert hits6[q][p] % cnt7[p] == 0
            row.append(hits6[q][p] // cnt7[p])
        ROWS.append(row)
    CAPS = [sum(1 for z in W6 if P6I[ptype(z)] == q) for q in range(11)]

    for resid, outside, mult in [
        ((4, 1), False, 5),
        ((3, 2), False, 5),
        ((3, 2), True, 4),
        ((2, 2, 1), False, 5),
    ]:
        cnt_p = [0] * 15
        for w in W7:
            p = P7I[ptype(w)]
            nz = [i for i, v in enumerate(w) if v > 0]
            for i, j in combinations(nz, 2):
                if outside and not (w[i] == 1 and w[j] == 1):
                    continue
                z = list(w)
                z[i] -= 1
                z[j] -= 1
                if ptype(z) == resid:
                    cnt_p[p] += 1
        row = []
        for p in range(15):
            assert cnt_p[p] % cnt7[p] == 0
            row.append(cnt_p[p] // cnt7[p])
        ROWS.append(row)
        CAPS.append(sum(1 for u in W5 if ptype(u) == resid) * mult)

    ROLES = [
        ("a", 6, (4, 1)), ("c", 9, (3, 2)), ("e", 9, (3, 1)), ("g", 10, (3, 1)),
        ("H", 7, (3, 3)), ("B", 3, (5, 1)), ("F", 5, (4, 2)), ("I", 8, (3, 2)),
        ("C", 2, (5, 2)), ("D", 4, (4, 3)), ("P", 5, (4, 1)),
    ]
    role_global_coeff = [[0] * 15 for _ in range(11)]
    for w in W7:
        p = P7I[ptype(w)]
        for i in range(11):
            if w[i] < 3:
                continue
            for j in range(11):
                if j == i or w[j] == 0:
                    continue
                for r_idx, (_, rp, (m0, m1)) in enumerate(ROLES):
                    if p == rp and w[i] == m0 and w[j] == m1:
                        role_global_coeff[r_idx][p] += 1
    for r_idx in range(11):
        for p in range(15):
            assert role_global_coeff[r_idx][p] % cnt7[p] == 0
            role_global_coeff[r_idx][p] //= cnt7[p]

    MARKED = [
        ((3, 3), (3, 3), 1, [0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0]),
        ((5, 1), (5, 1), 1, [0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0]),
        ((4, 2), (4, 2), 1, [0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 0]),
        ((4, 1, 1), (4, 1), 9, [2, 0, 0, 0, 0, 1, 1, 0, 0, 0, 1]),
        ((3, 2, 1), (3, 2), 9, [0, 2, 0, 0, 1, 0, 1, 1, 0, 0, 0]),
        ((3, 2, 1), (3, 1), 9, [0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1]),
        ((3, 1, 1, 1), (3, 1), 36, [1, 1, 1, 3, 0, 0, 0, 0, 0, 0, 0]),
    ]
    for stp, (z0, z1), cap_exp, coeffs_exp in MARKED:
        shs = {z for z in W6 if ptype(z) == stp and z[0] == z0 and z[1] == z1}
        assert len(shs) == cap_exp
        for r_idx, (_, rp, (m0, m1)) in enumerate(ROLES):
            ws = [w for w in W7 if P7I[ptype(w)] == rp and w[0] == m0 and w[1] == m1]
            hits = {len(set(shadows_of(w)) & shs) for w in ws}
            assert hits == {coeffs_exp[r_idx]}

    max_L17 = 0
    max_ace2g = 0
    max_L16 = 0
    for H in range(2):
        for D in range(2 - H):
            for B in range(2):
                for C_ in range(2 - B):
                    for F in range(2 - C_ - D):
                        for a in range((9 - B - F) // 2 + 1):
                            for P_ in range(9 - B - F - 2 * a + 1):
                                for c in range((9 - F - H) // 2 + 1):
                                    for I in range(9 - F - H - 2 * c + 1):
                                        for e in range(9 - I - P_ + 1):
                                            rem36 = 36 - a - c - e
                                            if rem36 < 0:
                                                continue
                                            g = rem36 // 3
                                            max_L17 = max(
                                                max_L17,
                                                a + c + e + g + H + B + F + I + C_ + D + P_,
                                            )
                                            max_ace2g = max(max_ace2g, a + c + e + 2 * g)
                                            max_L16 = max(
                                                max_L16,
                                                a + 3 * c + e + 2 * g + 2 * H + B + 2 * F + I + C_ + D,
                                            )
    assert (max_L17, max_ace2g, max_L16) == (25, 29, 40)
    assert (10 * max_ace2g + 120) // 4 == 102
    ROWS.append([0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 3, 0, 0, 0, 0])
    CAPS.append(11 * 102)
    L16_w = [1, 3, 1, 2, 2, 1, 2, 1, 1, 1, 0]
    ROWS.append([sum(L16_w[r] * role_global_coeff[r][p] for r in range(11)) for p in range(15)])
    CAPS.append(110 * max_L16)
    ROWS.append([sum(role_global_coeff[r][p] for r in range(11)) for p in range(15)])
    CAPS.append(110 * max_L17)
    assert CAPS == [11, 110, 110, 495, 55, 990, 1320, 165, 1980, 2310, 462,
                    550, 550, 440, 2475, 1122, 4400, 2750]
    assert ROWS[16] == [0, 0, 1, 2, 1, 2, 3, 4, 2, 5, 8, 0, 0, 0, 0]
    assert ROWS[17] == [0, 0, 1, 2, 1, 2, 3, 2, 2, 3, 4, 0, 0, 0, 0]

    W_VEC = [1680, 300, 840, 0, 634, 94, 0, 576, 116, 288, 240, 334, 0, 0, 252, 60, 97, 109]
    for p in range(15):
        assert sum(W_VEC[j] * ROWS[j][p] for j in range(18)) == 1680 + (300 if p == 1 else 0)
    budget = sum(W_VEC[j] * CAPS[j] for j in range(18)) - 1680 * 1769
    assert budget == 2040

    pos_rows = [j for j in range(18) if W_VEC[j] > 0]
    assert len(pos_rows) == 14
    M_mat = [[Fraction(ROWS[j][p]) for p in range(15)] for j in pos_rows]
    M_mat.append([Fraction(1 if p == 1 else 0) for p in range(15)])
    Minv = invert_fraction_matrix(M_mat)
    weights_15 = [W_VEC[j] for j in pos_rows] + [300]
    sl_allocs = []

    def enum_sl(idx, rem, cur):
        if idx == 15:
            if rem == 0:
                sl_allocs.append(tuple(cur))
            return
        w = weights_15[idx]
        for v in range(rem // w + 1):
            cur.append(v)
            enum_sl(idx + 1, rem - v * w, cur)
            cur.pop()

    enum_sl(0, budget, [])
    assert len(sl_allocs) == 7765

    profs = []
    for alloc in sl_allocs:
        rhs = [Fraction(CAPS[pos_rows[i]] - alloc[i]) for i in range(14)] + [Fraction(alloc[14])]
        xf = [sum(Minv[p][k] * rhs[k] for k in range(15)) for p in range(15)]
        if any(v.denominator != 1 or v < 0 for v in xf):
            continue
        x = tuple(int(v) for v in xf)
        if sum(x) != 1769:
            continue
        if all(sum(ROWS[j][p] * x[p] for p in range(15)) <= CAPS[j] for j in range(18)):
            profs.append(x)
    profs = sorted(set(profs))
    assert len(profs) == 4398
    gt27 = [x for x in profs if x[14] >= 27]
    eq26 = [x for x in profs if x[14] == 26]
    lt26 = [x for x in profs if x[14] < 26]
    assert (len(gt27), len(eq26), len(lt26)) == (4346, 52, 0)
    return W7, W6, W5, profs, set(eq26)


# ============================================================================
# (b) Raw C_2(2^2,1^7) universe and orbits (g = (0 1)(2 3))
# ============================================================================


def build_raw_universe(W7, W6):
    W7I = {w: i for i, w in enumerate(W7)}
    W6I = {z: i for i, z in enumerate(W6)}
    W7P = [P7I[ptype(w)] for w in W7]
    W6P = [P6I[ptype(z)] for z in W6]
    cnt7 = [0] * 15
    cnt6 = [0] * 11
    for p in W7P:
        cnt7[p] += 1
    for q in W6P:
        cnt6[q] += 1
    rows6 = [[0] * 15 for _ in range(11)]
    for wi, w in enumerate(W7):
        p = W7P[wi]
        for z in shadows_of(w):
            rows6[W6P[W6I[z]]][p] += 1
    for q in range(11):
        for p in range(15):
            assert rows6[q][p] % cnt7[p] == 0
            rows6[q][p] //= cnt7[p]

    for w in W7[:100]:
        assert act_g(act_g(w)) == w

    sh_orb_of = {}
    sh_orbits = []
    for zi, z in enumerate(W6):
        if zi in sh_orb_of:
            continue
        gz = act_g(z)
        gzi = W6I[gz]
        so = len(sh_orbits)
        if gzi == zi:
            sh_orbits.append((z,))
            sh_orb_of[zi] = so
        else:
            assert act_g(gz) == z
            sh_orbits.append((z, gz))
            sh_orb_of[zi] = so
            sh_orb_of[gzi] = so
    stype = [W6P[W6I[o[0]]] for o in sh_orbits]
    fixed_sh = [i for i, o in enumerate(sh_orbits) if len(o) == 1]
    free_sh = [i for i, o in enumerate(sh_orbits) if len(o) == 2]
    assert len(fixed_sh) == 1432 and len(free_sh) == 3288
    assert len(sh_orbits) == 4720

    seen = set()
    fixed_words = []
    free_adm = []
    free_col = 0
    free_to_fixed_sh_collisions = 0
    for wi, w in enumerate(W7):
        if wi in seen:
            continue
        gw = act_g(w)
        gwi = W7I[gw]
        if gwi == wi:
            seen.add(wi)
            sh = [W6I[z] for z in shadows_of(w)]
            cov = frozenset(sh_orb_of[zi] for zi in sh)
            assert len(sh) == sum(len(sh_orbits[so]) for so in cov)
            fixed_words.append((w, W7P[wi], cov))
        else:
            seen.add(wi)
            seen.add(gwi)
            sh1 = set(W6I[z] for z in shadows_of(w))
            sh2 = set(W6I[z] for z in shadows_of(gw))
            if sh1 & sh2:
                free_col += 1
            else:
                cov = frozenset(sh_orb_of[zi] for zi in sh1)
                cov2 = frozenset(sh_orb_of[zi] for zi in sh2)
                assert cov == cov2
                for so in cov:
                    if len(sh_orbits[so]) == 1:
                        free_to_fixed_sh_collisions += 1
                assert len(sh1 | sh2) == 2 * len(cov)
                free_adm.append(((w, gw), W7P[wi], cov))
    assert len(fixed_words) == 2920
    assert len(free_adm) == 5400
    assert free_col == 2864
    assert len(fixed_words) + 2 * (len(free_adm) + free_col) == 19448
    assert free_to_fixed_sh_collisions == 0
    touched_free = set().union(*(cov for _, _, cov in free_adm))
    assert touched_free == set(free_sh)
    touched_fixed = set().union(*(cov for _, _, cov in fixed_words))
    assert set(fixed_sh) <= touched_fixed

    t14_fixed = [(w, cov) for w, p, cov in fixed_words if p == 14]
    t14_free = [(orb, cov) for orb, p, cov in free_adm if p == 14]
    assert len(t14_fixed) == 78 and len(t14_free) == 42
    assert len(t14_fixed) + 2 * len(t14_free) == 162

    N = len(fixed_words)
    M = len(free_adm)
    cover = collections.defaultdict(list)
    for u, (_, _, cov) in enumerate(fixed_words):
        for so in cov:
            cover[so].append(u + 1)
    for j, (_, _, cov) in enumerate(free_adm):
        for so in cov:
            cover[so].append(N + j + 1)
    base = []
    for so, lst in cover.items():
        for a in range(len(lst)):
            for b in range(a + 1, len(lst)):
                base.append([-lst[a], -lst[b]])
    bytype_f = [[] for _ in range(15)]
    bytype_w = [[] for _ in range(15)]
    for u, (_, p, _) in enumerate(fixed_words):
        bytype_f[p].append(u + 1)
    for j, (_, p, _) in enumerate(free_adm):
        bytype_w[p].append(N + j + 1)
    return dict(
        W7=W7, W6=W6, W7I=W7I, W6I=W6I, rows6=rows6, caps6=cnt6,
        sh_orbits=sh_orbits, sh_orb_of=sh_orb_of, stype=stype,
        fixed_sh=fixed_sh, free_sh=free_sh,
        fixed_words=fixed_words, free_adm=free_adm, free_col=free_col,
        t14_fixed=t14_fixed, t14_free=t14_free,
        N=N, M=M, cover=cover, base=base,
        bytype_f=bytype_f, bytype_w=bytype_w,
    )


# ============================================================================
# Exact weighted-IS sequential counter encoder (PySAT seqcounter compatible)
# ============================================================================


def type14_vertices(U):
    verts = []
    for w, cov in U["t14_fixed"]:
        verts.append((1, cov, (w,)))
    for orb, cov in U["t14_free"]:
        verts.append((2, cov, tuple(orb)))
    return verts


def build_weighted_is_cnf(verts, bound, base_bool=None):
    """
    Prefix: free-vertex literal equivalences + pairwise conflict clauses.
    Cardinality: exact AtLeast(1..nlit, bound) sequential counter encoded as
    AtMost(y=-x, nlit-bound) with PySAT-compatible variable allocation/order.
    Returns clauses, nv, lits_per, wval (if base_bool given), aux map.
    """
    top = 0
    lits_per = []
    for w, _, _ in verts:
        if w == 1:
            top += 1
            lits_per.append([top])
        else:
            top += 1
            a = top
            top += 1
            b = top
            lits_per.append([a, b])
    nlit = top
    clauses = []
    for i, (w, cov, words) in enumerate(verts):
        if w == 2:
            a, b = lits_per[i]
            clauses.append([-a, b])
            clauses.append([a, -b])
    for i in range(len(verts)):
        ci = verts[i][1]
        for j in range(i + 1, len(verts)):
            if ci & verts[j][1]:
                for a in lits_per[i]:
                    for b in lits_per[j]:
                        clauses.append([-a, -b])
    n_prefix = len(clauses)
    aux = {}
    if 0 < bound <= nlit:
        b = bound
        K = nlit - b
        if K >= 1:
            v = nlit

            def new_state(i, j):
                nonlocal v
                v += 1
                aux[(i, j)] = v
                return v

            for j in range(1, K + 1):
                if (j, j) not in aux:
                    new_state(j, j)
                if b >= 2:
                    new_state(j + 1, j)
                if j < K:
                    new_state(j + 1, j + 1)
            for d in range(2, b):
                for j in range(1, K + 1):
                    new_state(j + d, j)
            nv = v
            card = []
            for d in range(b):
                for j in range(1, K + 1):
                    i = j + d
                    vij = aux[(i, j)]
                    if j == 1:
                        card.append([i, vij])
                    if (i + 1, j) in aux:
                        card.append([-vij, aux[(i + 1, j)]])
                    if (i + 1, j + 1) in aux:
                        card.append([i + 1, -vij, aux[(i + 1, j + 1)]])
                    if j == K:
                        card.append([i + 1, -vij])
            clauses.extend(card)
        else:
            nv = nlit
    elif bound <= 0:
        nv = nlit
        clauses.append([])
    else:
        nv = nlit
    wval = None
    if base_bool is not None:
        assert len(base_bool) == nlit + 1
        base_true = [False] + list(base_bool[1:])
        # witness value of x_i is base_true[i]; y_i = not x_i
        pref_y = [0] * (nlit + 1)
        for i in range(1, nlit + 1):
            pref_y[i] = pref_y[i - 1] + (0 if base_true[i] else 1)
        wval = [False] * (nv + 1)
        for i in range(1, nlit + 1):
            wval[i] = base_true[i]
        for (i, j), v in aux.items():
            wval[v] = (pref_y[i] >= j)
    return clauses, nv, lits_per, wval, aux, n_prefix


def clauses_satisfied_by_wval(clauses, wval):
    bad = 0
    for cl in clauses:
        sat = False
        for lit in cl:
            v = wval[abs(lit)]
            if (v and lit > 0) or ((not v) and lit < 0):
                sat = True
                break
        if not sat:
            bad += 1
    return bad


# ============================================================================
# full_hole2 profile encoder (Tseitin adder + holes + weighted_atmost)
# ============================================================================


class IndepCircuit:
    def __init__(self, top, witness_vals=None):
        self.nv = top
        self.clauses = []
        self.none_none_hits = 0
        self.wval = dict(witness_vals) if witness_vals is not None else None

    def newvar(self, val=None):
        self.nv += 1
        if self.wval is not None:
            assert val is not None
            self.wval[self.nv] = bool(val)
        return self.nv

    def _lv(self, lit):
        v = self.wval[abs(lit)]
        return v if lit > 0 else (not v)

    def add_clause(self, *cl):
        self.clauses.append(list(cl))

    def xor(self, a, b):
        val = (self._lv(a) ^ self._lv(b)) if self.wval is not None else None
        z = self.newvar(val)
        self.add_clause(a, b, -z)
        self.add_clause(-a, -b, -z)
        self.add_clause(a, -b, z)
        self.add_clause(-a, b, z)
        return z

    def and_(self, a, b):
        val = (self._lv(a) and self._lv(b)) if self.wval is not None else None
        z = self.newvar(val)
        self.add_clause(-a, -b, z)
        self.add_clause(a, -z)
        self.add_clause(b, -z)
        return z

    def or_(self, a, b):
        val = (self._lv(a) or self._lv(b)) if self.wval is not None else None
        z = self.newvar(val)
        self.add_clause(a, b, -z)
        self.add_clause(-a, z)
        self.add_clause(-b, z)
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
                self.none_none_hits += 1
                if carry is not None:
                    out.append(carry)
                    carry = None
                else:
                    out.append(None)
                continue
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
        assert all(b is not None for b in bits[0])
        return bits[0]

    def enforce_eq_const(self, bits, k):
        kb = []
        kk = k
        while kk:
            kb.append(bool(kk & 1))
            kk >>= 1
        m = max(len(bits), len(kb))
        for i in range(m):
            b = bits[i] if i < len(bits) else None
            kv = kb[i] if i < len(kb) else False
            if b is None:
                if kv:
                    self.add_clause()
            else:
                if kv:
                    self.add_clause(b)
                else:
                    self.add_clause(-b)


def weighted_atmost(C, lits_w, k):
    if k < 0:
        C.add_clause()
        return
    items = []
    for lit, w in lits_w:
        if w <= 0:
            continue
        if w > k:
            C.add_clause(-lit)
        else:
            items.append((lit, w))
    if not items or k <= 0:
        for lit, w in items:
            C.add_clause(-lit)
        return
    if k == 1:
        for i in range(len(items)):
            for j in range(i + 1, len(items)):
                C.add_clause(-items[i][0], -items[j][0])
        return
    if sum(w for _, w in items) <= k:
        return
    prev = [None] * (k + 1)
    running_w = 0
    running_max = 0
    for idx, (lit, w) in enumerate(items):
        cur = [None] * (k + 1)
        running_max += w
        maxj = min(k, running_max)
        if C.wval is not None and C._lv(lit):
            running_w += w
        for j in range(1, maxj + 1):
            cur[j] = C.newvar(running_w >= j if C.wval is not None else None)
        for j in range(1, min(w, maxj) + 1):
            C.add_clause(-lit, cur[j])
        for j in range(1, maxj + 1):
            if prev[j] is not None:
                C.add_clause(-prev[j], cur[j])
        for j in range(w + 1, maxj + 1):
            if prev[j - w] is not None:
                C.add_clause(-lit, -prev[j - w], cur[j])
        for j in range(2, maxj + 1):
            C.add_clause(-cur[j], cur[j - 1])
        t = k + 1 - w
        if t >= 1 and prev[t] is not None:
            C.add_clause(-lit, -prev[t])
        prev = cur


def build_full_hole2_indep(U, x, slope_override=None, witness_vals=None):
    N, M = U["N"], U["M"]
    C = IndepCircuit(N + M, witness_vals=witness_vals)
    C.clauses.extend(U["base"])
    sh = U["sh_orbits"]
    stype = U["stype"]
    cover = U["cover"]
    for t in range(15):
        fvars = U["bytype_f"][t]
        wvars = U["bytype_w"][t]
        if not fvars and not wvars:
            if x[t] != 0:
                C.add_clause()
            continue
        lits = list(fvars)
        for w in wvars:
            lits.append(w)
            lits.append(w)
        bits = C.add_many(lits)
        C.enforce_eq_const(bits, x[t])
    rows6, caps6 = U["rows6"], U["caps6"]
    if slope_override is not None:
        slope = list(slope_override)
    else:
        slope = [caps6[q] - sum(rows6[q][t] * x[t] for t in range(15)) for q in range(11)]
    hvars = {}
    for so in range(len(sh)):
        covs = cover.get(so, [])
        hv_val = (not any(C._lv(v) for v in covs)) if C.wval is not None else None
        hv = C.newvar(hv_val)
        hvars[so] = hv
        for v in covs:
            C.add_clause(-hv, -v)
        C.add_clause(hv, *covs)
    for q in range(11):
        items = []
        for so in range(len(sh)):
            if stype[so] != q:
                continue
            items.append((hvars[so], 1 if len(sh[so]) == 1 else 2))
        weighted_atmost(C, items, slope[q])
    assert C.none_none_hits == 0
    return C.clauses, C.nv, C.wval


def stream_cnf_sha_and_write(clauses, nv, path=None):
    h = hashlib.sha256()
    h.update(f"p cnf {nv} {len(clauses)}\n".encode("ascii"))
    fh = open(path, "w") if path is not None else None
    chunk = []
    try:
        if fh is not None:
            fh.write(f"p cnf {nv} {len(clauses)}\n")
        for cl in clauses:
            line = " ".join(map(str, cl)) + " 0\n"
            chunk.append(line)
            if len(chunk) >= 4096:
                blob = "".join(chunk)
                h.update(blob.encode("ascii"))
                if fh is not None:
                    fh.write(blob)
                chunk.clear()
        if chunk:
            blob = "".join(chunk)
            h.update(blob.encode("ascii"))
            if fh is not None:
                fh.write(blob)
    finally:
        if fh is not None:
            fh.close()
    return h.hexdigest()


# ============================================================================
# Compact stdlib-only unit propagation (flat CSR)
# ============================================================================


class FastCNF:
    def __init__(self, clauses, maxvar):
        self.maxvar = maxvar
        ncl = len(clauses)
        self.ncl = ncl
        counts = array.array("I", [0]) * (2 * (maxvar + 1))
        lits = array.array("i")
        off = array.array("I", [0])
        ap = lits.append
        for cl in clauses:
            for l in cl:
                ap(l)
                counts[(abs(l) << 1) | (1 if l > 0 else 0)] += 1
            off.append(len(lits))
        self.lits = lits
        self.off = off
        occ_off = array.array("I", [0]) * (2 * (maxvar + 1) + 1)
        s = 0
        for i in range(2 * (maxvar + 1)):
            occ_off[i] = s
            s += counts[i]
        occ_off[2 * (maxvar + 1)] = s
        occ = array.array("I", [0]) * s
        cur = array.array("I", occ_off[:-1])
        for ci in range(ncl):
            for idx in range(off[ci], off[ci + 1]):
                l = lits[idx]
                key = (abs(l) << 1) | (1 if l > 0 else 0)
                p = cur[key]
                occ[p] = ci
                cur[key] = p + 1
        self.occ_off = occ_off
        self.occ = occ

    def propagate(self, assumptions):
        nv = self.maxvar
        val = bytearray(nv + 1)
        rem = array.array("I", (self.off[i + 1] - self.off[i] for i in range(self.ncl)))
        queue = []
        qappend = queue.append
        conflict = False

        def assign(l):
            nonlocal conflict
            v = abs(l)
            want = 1 if l > 0 else 2
            cur = val[v]
            if cur == want:
                return
            if cur != 0:
                conflict = True
                return
            val[v] = want
            qappend(l)

        for l in assumptions:
            assign(l)
        lits = self.lits
        off = self.off
        occ = self.occ
        occ_off = self.occ_off
        rems = rem
        head = 0
        while head < len(queue) and not conflict:
            l = queue[head]
            head += 1
            nl = -l
            key = (abs(nl) << 1) | (1 if nl > 0 else 0)
            for p in range(occ_off[key], occ_off[key + 1]):
                ci = occ[p]
                r = rems[ci] - 1
                rems[ci] = r
                if r == 0:
                    conflict = True
                    break
                if r == 1:
                    sat = False
                    unass = 0
                    for idx in range(off[ci], off[ci + 1]):
                        lit = lits[idx]
                        vv = val[abs(lit)]
                        if vv == 0:
                            unass = lit
                        elif (vv == 1) == (lit > 0):
                            sat = True
                            break
                    if not sat:
                        if unass == 0:
                            conflict = True
                            break
                        assign(unass)
        return val, conflict


# ============================================================================
# Controls
# ============================================================================


def make_planted_code(U):
    fixed = U["fixed_words"]
    free = U["free_adm"]
    N, M = U["N"], U["M"]
    allowed = {0, 1, 2, 3, 4, 5, 6, 7, 8, 14}
    rng = random.Random(7)
    fo = [u for u in range(N) if fixed[u][1] in allowed]
    wo = [j for j in range(M) if free[j][1] in allowed]
    rng.shuffle(fo)
    rng.shuffle(wo)
    used = set()
    sel_f = []
    sel_w = []
    for u in fo:
        sh = set(shadows_of(fixed[u][0]))
        if not (sh & used):
            sel_f.append(u)
            used |= sh
    for j in wo:
        sh = set()
        for w in free[j][0]:
            sh.update(shadows_of(w))
        if not (sh & used):
            sel_w.append(j)
            used |= sh
    words = [fixed[u][0] for u in sel_f] + [w for j in sel_w for w in free[j][0]]
    assert len(words) == len(set(words)) and len(words) >= 200
    W7set = set(U["W7"])
    wset = set(words)
    raw_sh = set()
    for w in words:
        assert w in W7set and sum(w) == 7 and all(v >= 0 for v in w)
        sw = set(shadows_of(w))
        assert not (sw & raw_sh)
        raw_sh |= sw
    assert all(act_g(w) in wset for w in words)
    x = [0] * 15
    for w in words:
        x[P7I[ptype(w)]] += 1
    assert sum(x) == len(words) and x[14] == 26
    init_wval = {i + 1: False for i in range(N + M)}
    for u in sel_f:
        init_wval[u + 1] = True
    for j in sel_w:
        init_wval[N + j + 1] = True
    base_ass = [((u + 1) if init_wval[u + 1] else -(u + 1)) for u in range(N)] + [
        ((N + j + 1) if init_wval[N + j + 1] else -(N + j + 1)) for j in range(M)
    ]
    return dict(words=words, wset=wset, raw_sh=raw_sh, x=tuple(x),
                sel_f=sel_f, sel_w=sel_w, init_wval=init_wval,
                base_ass=base_ass)


def run_controls(U, x14_clauses, x14_nv, manifest):
    print("\n" + "=" * 72)
    print("(d) DENSE PLANTED POSITIVE + CORRUPTED NEGATIVE CONTROLS")
    print("=" * 72)
    t0 = time.time()
    plant = make_planted_code(U)
    x = plant["x"]
    print(f"Planted code: {len(plant['words'])} words, {len(plant['raw_sh'])} "
          f"pairwise-disjoint raw shadows, profile x14={x[14]}, types="
          f"{sum(1 for v in x if v > 0)}/15 [OK]")

    # ---------------- x14_le26 weighted-IS encoder controls ----------------
    v14 = type14_vertices(U)
    assert len(v14) == 120
    bool_plant = [False] * 163
    top = 0
    for w, cov, words in v14:
        if w == 1:
            top += 1
            bool_plant[top] = (words[0] in plant["wset"])
        else:
            top += 1
            a = top
            top += 1
            b = top
            sel = (words[0] in plant["wset"])
            assert sel == (words[1] in plant["wset"])
            bool_plant[a] = sel
            bool_plant[b] = sel
    assert top == 162
    weight = sum(1 for i in range(1, 163) if bool_plant[i])
    assert weight == x[14] == 26

    # Exact bound-27 CNF was rebuilt in (c); check its hash against manifest.
    x14_entry = next(e for e in manifest["entries"] if e["label"] == "x14_le26")
    c53, nv53, lits_per53, wval53, aux53, npre53 = build_weighted_is_cnf(v14, 27)
    assert (nv53, len(c53), npre53) == (x14_entry["nv"], x14_entry["clauses"], 1596)
    assert len(lits_per53) == 120
    assert c53 == x14_clauses

    # Prefix/conflict clauses satisfied by the planted weighted-IS assignment.
    bad_pref = 0
    for cl in c53[:npre53]:
        sat = False
        for lit in cl:
            v = bool_plant[abs(lit)]
            if (v and lit > 0) or ((not v) and lit < 0):
                sat = True
                break
        if not sat:
            bad_pref += 1
    assert bad_pref == 0
    print(f"x14 weighted-IS positive: prefix {npre53} clauses all satisfied "
          f"by planted weight-{weight} independent set [OK]")

    # Same encoder with satisfiable bound = planted weight: witness satisfies ALL.
    cb, nvb, _, wvalb, _, _ = build_weighted_is_cnf(v14, weight, base_bool=bool_plant)
    assert clauses_satisfied_by_wval(cb, wvalb) == 0
    Fb = FastCNF(cb, nvb)
    base_lits_b = [i if bool_plant[i] else -i for i in range(1, 163)]
    valb, confb = Fb.propagate(base_lits_b)
    assert not confb
    print(f"x14 weighted-IS positive: generalized bound-{weight} encoder "
          f"(nv={nvb}, clauses={len(cb)}) admits planted selection, all clauses "
          f"satisfied, UP consistent [OK]")

    # Corrupted negative controls on the x14 weighted-IS encoder.
    F53 = FastCNF(c53, nv53)

    # 1. Add a conflicting type14 orbit vertex (both free literals if w=2).
    corr_conf = None
    for i, (w, cov, words) in enumerate(v14):
        if any(words_k in plant["wset"] for words_k in words):
            continue
        for j, (w2, cov2, words2) in enumerate(v14):
            if cov & cov2 and any(words_k in plant["wset"] for words_k in words2):
                corr_conf = (i, j)
                break
        if corr_conf:
            break
    assert corr_conf is not None
    ci, cj = corr_conf
    bad_bool = list(bool_plant)
    l0 = 1 + sum(1 if v14[k][0] == 1 else 2 for k in range(ci))
    for lit in (l0,) if v14[ci][0] == 1 else (l0, l0 + 1):
        bad_bool[lit] = True
    bad_ass = [i if bad_bool[i] else -i for i in range(1, 163)]
    _, conf = F53.propagate(bad_ass)
    assert conf
    print("x14 negative 1/4: conflicting orbit vertex added -> UP conflict [OK]")

    # 2. Break free-orbit equivalence clause (one of two literals true only).
    eq_idx = next(i for i, (w, _, _) in enumerate(v14)
                  if w == 2 and all(bool_plant[l] for l in
                                    ([1 + sum(1 if v14[k][0] == 1 else 2 for k in range(i))])))
    a = 1 + sum(1 if v14[k][0] == 1 else 2 for k in range(eq_idx))
    bad_bool = list(bool_plant)
    bad_bool[a] = True
    bad_bool[a + 1] = False
    bad_ass = [i if bad_bool[i] else -i for i in range(1, 163)]
    _, conf = F53.propagate(bad_ass)
    assert conf
    print("x14 negative 2/4: free-pair equivalence broken -> UP conflict [OK]")

    # 3. Drop one selected literal with tight bound=weight -> UP conflict.
    drop_idx = next(i for i in range(1, 163) if bool_plant[i])
    bad_bool = list(bool_plant)
    bad_bool[drop_idx] = False
    bad_ass = [i if bad_bool[i] else -i for i in range(1, 163)]
    _, conf = Fb.propagate(bad_ass)
    assert conf
    print("x14 negative 3/4: drop selected literal at tight bound -> UP conflict [OK]")

    # 4. Threshold bound=weight+1 with planted selection -> conflict.
    cp, nvp, _, _, _, _ = build_weighted_is_cnf(v14, weight + 1)
    Fp = FastCNF(cp, nvp)
    _, conf = Fp.propagate(base_lits_b)
    assert conf
    # Also the actual bound-27 x14_le26 CNF rejects the planted weight-26 selection.
    _, conf53 = F53.propagate(base_lits_b)
    assert conf53
    print("x14 negative 4/4: bound=weight+1 and exact bounds reject planted "
          "weight-26 selection -> UP conflict [OK]")
    print(f"x14 weighted-IS controls passed in {time.time()-t0:.2f}s")

    # -------------- full_hole2 profile encoder controls --------------
    t1 = time.time()
    cl_plant, nv_plant, wval_plant = build_full_hole2_indep(
        U, x, witness_vals=plant["init_wval"])
    bad = clauses_satisfied_by_wval(cl_plant, wval_plant)
    assert bad == 0
    print(f"full_hole2 positive: nv={nv_plant}, clauses={len(cl_plant)}, "
          f"100% satisfied by planted witness [OK]")
    Fplant = FastCNF(cl_plant, nv_plant)
    plant_base = plant["base_ass"]
    _, conf = Fplant.propagate(plant_base)
    assert not conf
    print("full_hole2 positive: UP from planted 8,320 base orbit assignment "
          "is conflict-free [OK]")

    # 1. Add a conflicting fixed word.
    N = U["N"]
    sel_base = set(u + 1 for u in plant["sel_f"]) | set(
        N + j + 1 for j in plant["sel_w"])
    conf_fixed = None
    for u in range(N):
        if u + 1 in sel_base:
            continue
        for so in U["fixed_words"][u][2]:
            if any(v in sel_base for v in U["cover"][so]):
                conf_fixed = u + 1
                break
        if conf_fixed:
            break
    assert conf_fixed is not None
    bad_ass = list(plant_base)
    bad_ass[conf_fixed - 1] = conf_fixed
    _, conf = Fplant.propagate(bad_ass)
    assert conf
    print(f"full_hole2 negative 1/6: add conflicting fixed word var={conf_fixed} "
          f"-> UP conflict [OK]")

    # 2. Add a conflicting free orbit.
    conf_free = None
    for j in range(U["M"]):
        if N + j + 1 in sel_base:
            continue
        for so in U["free_adm"][j][2]:
            if any(v in sel_base for v in U["cover"][so]):
                conf_free = N + j + 1
                break
        if conf_free:
            break
    assert conf_free is not None
    bad_ass = list(plant_base)
    bad_ass[conf_free - 1] = conf_free
    _, conf = Fplant.propagate(bad_ass)
    assert conf
    print(f"full_hole2 negative 2/6: add conflicting free orbit var={conf_free} "
          f"-> UP conflict [OK]")

    # 3. Drop one selected fixed word.
    drop_f = plant["sel_f"][0] + 1
    bad_ass = list(plant_base)
    bad_ass[drop_f - 1] = -drop_f
    _, conf = Fplant.propagate(bad_ass)
    assert conf
    print(f"full_hole2 negative 3/6: drop selected fixed word var={drop_f} "
          f"-> UP conflict [OK]")

    # 4. Drop one selected free orbit.
    drop_w = N + plant["sel_w"][0] + 1
    bad_ass = list(plant_base)
    bad_ass[drop_w - 1] = -drop_w
    _, conf = Fplant.propagate(bad_ass)
    assert conf
    print(f"full_hole2 negative 4/6: drop selected free orbit var={drop_w} "
          f"-> UP conflict [OK]")
    del Fplant

    # 5. Perturb profile x[14] += 1; forced planted base assignment must conflict.
    xp = list(x)
    xp[14] += 1
    cl_xp, nv_xp, _ = build_full_hole2_indep(U, tuple(xp))
    Fxp = FastCNF(cl_xp, nv_xp)
    _, conf = Fxp.propagate(plant_base)
    assert conf
    print("full_hole2 negative 5/6: profile perturb x14+=1 under forced "
          "planted base assignment -> UP conflict [OK]")
    del Fxp, cl_xp

    # 6. Tighten one hole budget slope[q] -= 1; forced base must conflict.
    rows6, caps6 = U["rows6"], U["caps6"]
    slope = [caps6[q] - sum(rows6[q][t] * x[t] for t in range(15)) for q in range(11)]
    q_star = max(range(11), key=lambda q: slope[q])
    assert slope[q_star] > 0
    sb = list(slope)
    sb[q_star] -= 1
    cl_sb, nv_sb, _ = build_full_hole2_indep(U, x, slope_override=sb)
    Fsb = FastCNF(cl_sb, nv_sb)
    _, conf = Fsb.propagate(plant_base)
    assert conf
    print(f"full_hole2 negative 6/6: tighten hole budget slope[{q_star}]="
          f"{slope[q_star]}->{sb[q_star]} under forced planted base assignment "
          f"-> UP conflict [OK]")
    del Fsb, cl_sb
    print(f"full_hole2 controls passed in {time.time()-t1:.2f}s")
    print(f"ALL CONTROLS PASSED in {time.time()-t0:.2f}s")


# ============================================================================
# Main verification
# ============================================================================


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--mini-drat", required=True, help="path to compiled mini_drat binary")
    args = ap.parse_args()
    t0 = time.time()

    print("=" * 72)
    print("(a) RAW MULTISETS, 18 GLOBAL ROWS/CAPS, 4,398 PROFILES")
    print("=" * 72)
    W7, W6, W5, profs, eq26_set = derive_rows_caps_and_profiles()
    print(f"Raw multisets: |W7|={len(W7)}, |W6|={len(W6)}, |W5|={len(W5)} [OK]")
    print("18 global rows/caps re-derived from raw multisets [OK]")
    print(f"Exact rational Gauss-Jordan profiles: {len(profs)} / 4398 "
          f"(x14>=27: 4346, x14==26: 52, x14<=25: 0) [OK]")

    with open(os.path.join(HERE, "certs", "manifest.json")) as f:
        manifest = json.load(f)
    entries = manifest["entries"]
    assert len(entries) == 53
    prof_entries = [e for e in entries if e["kind"] == "profile"]
    assert len(prof_entries) == 52
    assert len(set(e["idx"] for e in prof_entries)) == 52
    assert set(tuple(e["profile"]) for e in prof_entries) == eq26_set
    assert manifest["totals"]["proof_rup"] == 3483
    assert manifest["totals"]["proof_steps"] == 13093
    assert manifest["totals"]["proof_rat"] == 0
    print("Manifest 52 x14=26 profile vectors match exact profile set [OK]")

    print("\n" + "=" * 72)
    print("(b) C_2(2^2,1^7) ORBITS FROM RAW MULTISETS")
    print("=" * 72)
    U = build_raw_universe(W7, W6)
    print("Orbits: 2,920 fixed words, 5,400 admissible free 2-orbits, "
          "2,864 colliding; 1,432 fixed shadows, 3,288 free shadow orbits; "
          "0 free->fixed collisions [OK]")
    print("Type-14 orbit vertices: 78 fixed (w=1) + 42 free (w=2) "
          "= 120 vertices / 162 base literals [OK]")

    print("\n" + "=" * 72)
    print("(c) BYTE-FOR-BYTE CNF REBUILD + ARCHIVE + mini_drat (53 PROOFS)")
    print("=" * 72)
    tmpdir = tempfile.mkdtemp(prefix="c2_2e2_1769_replay_")
    cnfdir = os.path.join(tmpdir, "cnfs")
    proofdir = os.path.join(tmpdir, "proofs")
    os.makedirs(cnfdir)
    os.makedirs(proofdir)
    try:
        # Rebuild x14_le26.cnf
        v14 = type14_vertices(U)
        x14_clauses, x14_nv, lits_per, _, _, npre = build_weighted_is_cnf(v14, 27)
        assert npre == 1596 and len(x14_clauses) == 8778 and x14_nv == 3807
        x14_entry = next(e for e in entries if e["label"] == "x14_le26")
        x14_path = os.path.join(cnfdir, "x14_le26.cnf")
        sha = stream_cnf_sha_and_write(x14_clauses, x14_nv, x14_path)
        assert sha == x14_entry["cnf_sha256"], f"x14_le26.cnf SHA mismatch {sha}"
        assert len(x14_clauses) == x14_entry["clauses"] and x14_nv == x14_entry["nv"]
        print(f"x14_le26.cnf rebuilt byte-for-byte: nv={x14_nv}, "
              f"clauses={len(x14_clauses)}, SHA-256={sha} [OK]")

        # Rebuild all 52 profile_*.cnf files
        t1 = time.time()
        for k, e in enumerate(prof_entries, 1):
            idx = e["idx"]
            x = tuple(e["profile"])
            clauses, nv, _ = build_full_hole2_indep(U, x)
            path = os.path.join(cnfdir, f"profile_{idx}.cnf")
            sha = stream_cnf_sha_and_write(clauses, nv, path)
            assert nv == e["nv"] and len(clauses) == e["clauses"], f"profile {idx} shape mismatch"
            assert sha == e["cnf_sha256"], f"profile_{idx}.cnf SHA mismatch {sha}"
            if k % 13 == 0 or k == 52:
                print(f"  Rebuilt & SHA-256 matched {k}/52 profile CNFs "
                      f"[{time.time()-t1:.1f}s]", flush=True)
        print("All 52/52 profile_*.cnf byte-for-byte matched manifest [OK]")

        # Archive checksum + extraction
        arch_meta = manifest["archive"]
        arch_path = os.path.join(HERE, "certs", arch_meta["file"])
        assert os.path.getsize(arch_path) == arch_meta["bytes"] == 18948
        arch_sha = sha256_file(arch_path)
        assert arch_sha == arch_meta["sha256"]
        print(f"Archive {arch_meta['file']}: {arch_meta['bytes']} bytes, "
              f"SHA-256={arch_sha} [OK]")

        expected_files = {e["proof_file"]: e for e in entries}
        extracted = {}
        with tarfile.open(arch_path, "r:xz") as tf:
            for member in tf.getmembers():
                if not member.isfile():
                    continue
                base = os.path.basename(member.name)
                if base.startswith("._"):
                    continue
                assert base in expected_files, f"unexpected archive member {member.name}"
                assert base not in extracted
                data = tf.extractfile(member).read()
                sha = hashlib.sha256(data).hexdigest()
                e = expected_files[base]
                assert len(data) == e["proof_bytes"], f"size mismatch {base}"
                assert sha == e["proof_sha256"], f"proof SHA mismatch {base}"
                with open(os.path.join(proofdir, base), "wb") as f:
                    f.write(data)
                extracted[base] = e
        assert len(extracted) == 53, f"expected 53 payload proofs, got {len(extracted)}"
        assert sum(e["proof_rup"] for e in entries) == 3483
        print("Extracted 53/53 trimmed proofs; SHA-256 and sizes match manifest "
              "(total 3,483 RUP steps, 0 RAT) [OK]")

        # Verify every proof with freshly compiled mini_drat
        t2 = time.time()
        stat_re = re.compile(r"MINI_DRAT_VERIFIED steps=(\d+) rup=(\d+) rat=(\d+) del=(\d+)")
        verified = 0
        for e in entries:
            label = e["label"]
            cnf_path = os.path.join(cnfdir, label + ".cnf")
            proof_path = os.path.join(proofdir, label + ".drat")
            proc = subprocess.run([args.mini_drat, cnf_path, proof_path],
                                  capture_output=True, text=True, timeout=120)
            out = (proc.stdout or "") + (proc.stderr or "")
            assert proc.returncode == 0, f"mini_drat failed on {label}: {out}"
            m = stat_re.search(out)
            assert m, f"mini_drat output unparseable on {label}: {out}"
            steps, rup, rat, dele = map(int, m.groups())
            assert rat == 0 and e["proof_rat"] == 0, f"RAT nonzero on {label}"
            assert steps == e["proof_steps"] and rup == e["proof_rup"] and dele == e["proof_del"], (
                f"proof stats mismatch on {label}: got {(steps, rup, rat, dele)} "
                f"expected {(e['proof_steps'], e['proof_rup'], 0, e['proof_del'])}")
            verified += 1
        assert verified == 53
        print(f"mini_drat verified 53/53 trimmed pure-RUP proofs (rat=0) "
              f"[{time.time()-t2:.1f}s]")

        run_controls(U, x14_clauses, x14_nv, manifest)
    finally:
        for root, dirs, files in os.walk(tmpdir, topdown=False):
            for name in files:
                try:
                    os.remove(os.path.join(root, name))
                except OSError:
                    pass
            for name in dirs:
                try:
                    os.rmdir(os.path.join(root, name))
                except OSError:
                    pass
        try:
            os.rmdir(tmpdir)
        except OSError:
            pass

    print(f"\nALL C2(2^2,1^7) CHECKS PASSED in {time.time()-t0:.2f}s")


if __name__ == "__main__":
    main()
