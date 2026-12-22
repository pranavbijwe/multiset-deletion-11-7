#!/usr/bin/env python3
"""
Standalone zero-pickle stdlib-only replay for the C_2(2^3,1^5)-invariant
M(11,7) = 1769 elimination.

Everything is rebuilt from raw multisets W_7 / W_6 / W_5:
  (a) all 18 global rows/caps derived directly from raw multisets (rows 15-17
      derived inline, not hardcoded) and all 4,398 size-1,769 profiles via
      exact rational Gauss-Jordan;
  (b) C_2(2^3,1^5) orbits: 968 fixed words, 7,680 admissible free 2-orbits,
      1,560 colliding free orbits, 520 fixed shadows, 3,744 free shadow orbits,
      0 free-to-fixed-shadow collisions;
  (c) byte-for-byte rebuild of strong_group4398.cnf (171,273 vars, 1,477,769
      clauses, 25,990,353 bytes; SHA-256 b4e81a48...), asserting the exact hash;
  (d) dense planted positive control (>=300 words, pairwise-disjoint raw
      shadows) via direct assignment satisfaction and unit propagation, plus
      corrupted negative controls (drop_fixed, drop_free, add_conflict_fixed,
      add_conflict_free, perturb_profile) via direct unit propagation;
  (e) decompression of certs/pass2_trimmed.drat.xz and verification against
      strong_group4398.cnf with the freshly compiled mini_drat (rat == 0).
"""
import argparse
import array
import hashlib
import lzma
import os
import random
import re
import subprocess
import sys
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
ACT_G = (1, 0, 3, 2, 5, 4, 6, 7, 8, 9, 10)

EXPECTED_CNF_SHA = "b4e81a48b9e3dbe88a1ff16a28e1c1c14498b5a40f800a7ffc0907676d53cfdb"
EXPECTED_CNF_BYTES = 25990353
EXPECTED_CNF_VARS = 171273
EXPECTED_CNF_CLAUSES = 1477769
EXPECTED_XZ_BYTES = 12157808
EXPECTED_XZ_SHA = "32d6a4909318cc5bb906f0bef78d144555e218907977d09679787b2351602a51"
EXPECTED_DRAT_BYTES = 111868762
EXPECTED_DRAT_SHA = "4b211cf52535ea80d833b0fcfa94862797b8ffb29fc5527f36770a5fc3efda64"
EXPECTED_DRAT_LINES = 1397940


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
            assert sum(A[i][k] * inv[k][j] for k in range(n)) == (1 if i == j else 0)
    return inv


def derive_rows_caps_and_profiles():
    W7 = gen_multisets(7, 11)
    W6 = gen_multisets(6, 11)
    W5 = gen_multisets(5, 11)
    assert (len(W7), len(W6), len(W5)) == (19448, 8008, 3003)
    assert (len(set(W7)), len(set(W6)), len(set(W5))) == (19448, 8008, 3003)

    # Rows 0..10: exact raw W7 -> W6 one-deletion shadow incidences.
    cnt7 = [0] * 15
    hits6 = [[0] * 15 for _ in range(11)]
    for w in W7:
        p = P7I[ptype(w)]
        cnt7[p] += 1
        sh = shadows_of(w)
        assert len(sh) == len(set(sh))
        for z in sh:
            hits6[P6I[ptype(z)]][p] += 1
    ROWS = []
    for q in range(11):
        row = []
        for p in range(15):
            assert hits6[q][p] % cnt7[p] == 0
            row.append(hits6[q][p] // cnt7[p])
        ROWS.append(row)
    CAPS = [sum(1 for z in W6 if P6I[ptype(z)] == q) for q in range(11)]
    assert sum(CAPS) == 8008

    # Rows 11..14: exact residual matching bounds over raw W5 (K_11 -> 5,
    # outside-K_9 -> 4).
    for resid, outside, mult in [
        ((4, 1), False, 5),
        ((3, 2), False, 5),
        ((3, 2), True, 4),
        ((2, 2, 1), False, 5),
    ]:
        u_list = [u for u in W5 if ptype(u) == resid]
        u0 = u_list[0]
        avail0 = [i for i in range(11) if (not outside or u0[i] == 0)]
        assert len(avail0) // 2 == mult
        cnt_p = [0] * 15
        for u in u_list:
            verts = [i for i in range(11) if (not outside or u[i] == 0)]
            assert len(verts) == len(avail0)
            for i, j in combinations(verts, 2):
                w = list(u)
                w[i] += 1
                w[j] += 1
                cnt_p[P7I[ptype(w)]] += 1
        row = []
        for p in range(15):
            assert cnt_p[p] % cnt7[p] == 0
            row.append(cnt_p[p] // cnt7[p])
        ROWS.append(row)
        CAPS.append(len(u_list) * mult)

    # Marked ordered-pair (0,1) roles counted directly on raw W7.
    ROLES = [
        ("a", 6, (4, 1)), ("c", 9, (3, 2)), ("e", 9, (3, 1)),
        ("g", 10, (3, 1)), ("H", 7, (3, 3)), ("B", 3, (5, 1)),
        ("F", 5, (4, 2)), ("I", 8, (3, 2)), ("C", 2, (5, 2)),
        ("D", 4, (4, 3)), ("P", 5, (4, 1)),
    ]
    role_global = [[0] * 15 for _ in range(11)]
    for w in W7:
        p = P7I[ptype(w)]
        for r_idx, (_, rp, (m0, m1)) in enumerate(ROLES):
            if p != rp:
                continue
            for u in range(11):
                if w[u] != m0:
                    continue
                for v in range(11):
                    if u != v and w[v] == m1:
                        role_global[r_idx][p] += 1
    for r_idx in range(11):
        for p in range(15):
            assert role_global[r_idx][p] % cnt7[p] == 0
            role_global[r_idx][p] //= cnt7[p]

    # Verify the 7 marked shadow inequalities directly on raw W6/W7 at (0,1).
    MARKED_SHADOWS = [
        ((3, 3), (3, 3), 1, [0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0]),
        ((5, 1), (5, 1), 1, [0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0]),
        ((4, 2), (4, 2), 1, [0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 0]),
        ((4, 1, 1), (4, 1), 9, [2, 0, 0, 0, 0, 1, 1, 0, 0, 0, 1]),
        ((3, 2, 1), (3, 2), 9, [0, 2, 0, 0, 1, 0, 1, 1, 0, 0, 0]),
        ((3, 2, 1), (3, 1), 9, [0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1]),
        ((3, 1, 1, 1), (3, 1), 36, [1, 1, 1, 3, 0, 0, 0, 0, 0, 0, 0]),
    ]
    for s_pt, (z0, z1), cap_exp, coeff_exp in MARKED_SHADOWS:
        S_set = {z for z in W6 if ptype(z) == s_pt and z[0] == z0 and z[1] == z1}
        assert len(S_set) == cap_exp
        for r_idx, (_, rp, (m0, m1)) in enumerate(ROLES):
            ws = [w for w in W7 if P7I[ptype(w)] == rp and w[0] == m0 and w[1] == m1]
            assert ws
            hits = {len(set(shadows_of(w)) & S_set) for w in ws}
            assert hits == {coeff_exp[r_idx]}, (s_pt, r_idx, hits, coeff_exp[r_idx])

    # Row 15 derived inline from raw W7 symbol-marked incidences:
    # for fixed u, A(u) + B(u) + 3 D(u) <= 102, summed over 11 symbols.
    cnt15 = [0] * 15
    for w in W7:
        p = P7I[ptype(w)]
        pt = PARTS7[p]
        if pt == (4, 1, 1, 1):
            cnt15[p] += sum(1 for v in w if v == 4)
        elif pt == (3, 2, 1, 1):
            cnt15[p] += sum(1 for v in w if v == 3)
        elif pt == (3, 1, 1, 1, 1):
            cnt15[p] += 3 * sum(1 for v in w if v == 3)
    row15 = []
    for p in range(15):
        assert cnt15[p] % cnt7[p] == 0
        row15.append(cnt15[p] // cnt7[p])
    assert row15 == [0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 3, 0, 0, 0, 0]
    max_pair_15 = 0
    for a_ in range(5):
        for c_ in range(5):
            for e_ in range(10):
                for g_ in range(10):
                    if a_ + c_ + e_ + 3 * g_ <= 36:
                        max_pair_15 = max(max_pair_15, 4 * (a_ + c_ + e_) + 9 * g_)
    assert max_pair_15 == 123
    cap15 = 11 * ((10 * max_pair_15) // 12)
    assert cap15 == 1122
    ROWS.append(row15)
    CAPS.append(cap15)

    # Rows 16 & 17: exhaustive enumeration of all local marked-pair integer
    # states gives exact local maxima L16 = 40 and L17 = 25 over 110 pairs.
    max_L16 = 0
    max_L17 = 0
    n_states = 0
    for C_ in (0, 1):
        for D_ in (0, 1):
            if C_ + D_ > 1:
                continue
            for F_ in (0, 1 - C_ - D_):
                for H_ in (0, 1 - D_):
                    for B_ in (0, 1 - C_):
                        for P_ in range(10 - B_ - F_):
                            amax = (9 - B_ - F_ - P_) // 2
                            for I_ in range(10 - H_ - F_):
                                if I_ + P_ > 9:
                                    continue
                                cmax = (9 - H_ - F_ - I_) // 2
                                emax = 9 - I_ - P_
                                for a_ in range(amax + 1):
                                    for c_ in range(cmax + 1):
                                        for e_ in range(emax + 1):
                                            rem = 36 - a_ - c_ - e_
                                            if rem < 0:
                                                continue
                                            for g_ in range(rem // 3 + 1):
                                                n_states += 1
                                                v16 = (a_ + 3 * c_ + e_ + 2 * g_ + 2 * H_ + B_
                                                       + 2 * F_ + I_ + C_ + D_)
                                                v17 = (a_ + c_ + e_ + g_ + H_ + B_ + F_
                                                       + I_ + C_ + D_ + P_)
                                                if v16 > max_L16:
                                                    max_L16 = v16
                                                if v17 > max_L17:
                                                    max_L17 = v17
    assert max_L16 == 40 and max_L17 == 25
    assert n_states == 828098
    L16_w = [1, 3, 1, 2, 2, 1, 2, 1, 1, 1, 0]
    L17_w = [1] * 11
    ROWS.append([sum(L16_w[r] * role_global[r][p] for r in range(11)) for p in range(15)])
    CAPS.append(110 * max_L16)
    ROWS.append([sum(L17_w[r] * role_global[r][p] for r in range(11)) for p in range(15)])
    CAPS.append(110 * max_L17)
    assert len(ROWS) == 18 and len(CAPS) == 18
    assert CAPS == [11, 110, 110, 495, 55, 990, 1320, 165, 1980, 2310, 462,
                    550, 550, 440, 2475, 1122, 4400, 2750]
    assert ROWS[16] == [0, 0, 1, 2, 1, 2, 3, 4, 2, 5, 8, 0, 0, 0, 0]
    assert ROWS[17] == [0, 0, 1, 2, 1, 2, 3, 2, 2, 3, 4, 0, 0, 0, 0]

    # Exact dual weight identity and slack budget.
    W_VEC = [1680, 300, 840, 0, 634, 94, 0, 576, 116, 288, 240, 334, 0, 0, 252, 60, 97, 109]
    for p in range(15):
        assert sum(W_VEC[j] * ROWS[j][p] for j in range(18)) == 1680 + (300 if p == 1 else 0)
    cap_wt = sum(W_VEC[j] * CAPS[j] for j in range(18))
    assert cap_wt == 2973960
    budget = cap_wt - 1680 * 1769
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
    return W7, W6, W5, ROWS, CAPS, profs, n_states


# ============================================================================
# (b) Raw C_2(2^3,1^5) universe and orbits (g = (0 1)(2 3)(4 5))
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

    for w in W7[:200]:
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
    assert len(fixed_sh) == 520 and len(free_sh) == 3744
    assert len(sh_orbits) == 4264
    assert all(len(o) == 1 for o in sh_orbits if len(o) == 1)

    seen = set()
    fixed_words = []
    free_adm = []
    free_col = 0
    free_to_fixed_collisions = 0
    for wi, w in enumerate(W7):
        if wi in seen:
            continue
        gw = act_g(w)
        gwi = W7I[gw]
        if gwi == wi:
            seen.add(wi)
            sh = [W6I[z] for z in shadows_of(w)]
            cov = frozenset(sh_orb_of[zi] for zi in sh)
            union_sh = set()
            for so in cov:
                union_sh.update(W6I[z] for z in sh_orbits[so])
            assert union_sh == set(sh)
            fcv = [0] * 11
            for so in cov:
                if len(sh_orbits[so]) == 1:
                    fcv[stype[so]] += 1
            fixed_words.append({"w": w, "p": W7P[wi], "cov": cov, "fcv": fcv})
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
                        free_to_fixed_collisions += 1
                assert len(sh1 | sh2) == 2 * len(cov)
                free_adm.append({"o": (w, gw), "p": W7P[wi], "cov": cov})
    assert len(fixed_words) == 968
    assert len(free_adm) == 7680
    assert free_col == 1560
    assert len(fixed_words) + 2 * (len(free_adm) + free_col) == 19448
    assert free_to_fixed_collisions == 0
    touched_free = set().union(*(d["cov"] for d in free_adm))
    assert touched_free == set(free_sh)
    assert not (touched_free & set(fixed_sh))
    touched_fixed = set().union(*(d["cov"] for d in fixed_words))
    assert set(fixed_sh) <= touched_fixed
    return dict(
        W7=W7, W6=W6, W7I=W7I, W6I=W6I, rows6=rows6, caps6=cnt6,
        sh_orbits=sh_orbits, sh_orb_of=sh_orb_of, stype=stype,
        fixed_sh=fixed_sh, free_sh=free_sh,
        fixed_data=fixed_words, free_adm=free_adm, free_col=free_col,
    )


# ============================================================================
# (c) Exact independent CNF circuit builder (witness-aware, byte-identical)
# ============================================================================


class IndepCircuit:
    def __init__(self, top, witness_vals=None):
        self.nv = top
        self.clauses = []
        self.wval = dict(witness_vals) if witness_vals is not None else None
        self.none_none_hits = 0

    def newvar(self, val=None):
        self.nv += 1
        if self.wval is not None:
            assert val is not None
            self.wval[self.nv] = bool(val)
        return self.nv

    def lit_val(self, lit):
        if lit is None:
            return False
        b = self.wval[abs(lit)]
        return b if lit > 0 else (not b)

    def add_clause(self, *cl):
        self.clauses.append(list(cl))

    def xor(self, a, b):
        val = (self.lit_val(a) ^ self.lit_val(b)) if self.wval is not None else None
        z = self.newvar(val)
        self.add_clause(a, b, -z)
        self.add_clause(-a, -b, -z)
        self.add_clause(a, -b, z)
        self.add_clause(-a, b, z)
        return z

    def and_(self, a, b):
        val = (self.lit_val(a) and self.lit_val(b)) if self.wval is not None else None
        z = self.newvar(val)
        self.add_clause(-a, -b, z)
        self.add_clause(a, -z)
        self.add_clause(b, -z)
        return z

    def or_(self, a, b):
        val = (self.lit_val(a) or self.lit_val(b)) if self.wval is not None else None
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
            if a is None:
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
        assert all(x is not None for x in bits[0]), "Unexpected None inside add_many!"
        return bits[0]


def const_lit_bits(k, true_lit):
    assert k >= 0
    out = []
    t = k
    while t:
        out.append(true_lit if (t & 1) else None)
        t >>= 1
    return out


def mk_xnor(C, a, b):
    if a is None and b is None:
        return ("true", None)
    if a is None:
        return ("lit", -b)
    if b is None:
        return ("lit", -a)
    if a == b:
        return ("true", None)
    if a == -b:
        return ("false", None)
    val = (C.lit_val(a) == C.lit_val(b)) if C.wval is not None else None
    z = C.newvar(val)
    C.add_clause(-a, -b, z)
    C.add_clause(a, b, z)
    C.add_clause(a, -b, -z)
    C.add_clause(-a, b, -z)
    return ("lit", z)


def mk_and(C, state, lit):
    if state[0] == "false":
        return state
    if lit is None:
        return state
    if state[0] == "true":
        return ("lit", lit)
    if C.wval is not None:
        sval = C.lit_val(state[1])
        val = sval and C.lit_val(lit)
    else:
        val = None
    z = C.newvar(val)
    a = state[1]
    C.add_clause(-a, -lit, z)
    C.add_clause(a, -z)
    C.add_clause(lit, -z)
    return ("lit", z)


def enforce_le_bits(C, A, B):
    m = max(len(A), len(B))
    eq = ("true", None)
    for i in range(m - 1, -1, -1):
        a = A[i] if i < len(A) else None
        b = B[i] if i < len(B) else None
        if eq[0] == "false":
            break
        if a is not None and b is None:
            if eq[0] == "true":
                C.add_clause(-a)
            else:
                C.add_clause(-eq[1], -a)
        elif a is not None and b is not None:
            if eq[0] == "true":
                C.add_clause(-a, b)
            else:
                C.add_clause(-eq[1], -a, b)
        kind, x = mk_xnor(C, a, b)
        if kind == "false":
            eq = ("false", None)
        elif kind == "true":
            pass
        else:
            eq = mk_and(C, eq, x)


def add_bit_vectors(C, vecs):
    out = []
    for v in vecs:
        if not v:
            continue
        out = C.add_bits(out, v)
    return out


def scale_bits(C, bits, c):
    if c == 0 or not bits:
        return []
    vecs = []
    j = 0
    t = c
    while t:
        if t & 1:
            vecs.append([None] * j + list(bits))
        t >>= 1
        j += 1
    return add_bit_vectors(C, vecs)


def weighted_sum_bits(C, Xbits, coeffs):
    return add_bit_vectors(C, [scale_bits(C, Xbits[p], c) for p, c in enumerate(coeffs) if c])


def profile_kvec(x, ROWS, CAPS):
    k = []
    for q in range(11):
        sl = CAPS[q] - sum(ROWS[q][p] * x[p] for p in range(15))
        assert sl >= 0
        k.append(sl // 2)
    return tuple(k)


def selector_clauses(X, x, s):
    out = []
    for p in range(15):
        v = x[p]
        xb = X[p]
        m = max(len(xb), v.bit_length())
        for i in range(m):
            b = xb[i] if i < len(xb) else None
            want = (v >> i) & 1
            if b is None:
                if want:
                    out.append([-s])
            else:
                out.append([-s, b] if want else [-s, -b])
    return out


def build_group_cnf(G, base_true=None):
    fd, fa = G["fixed_data"], G["free_adm"]
    N, M = len(fd), len(fa)
    ROWS, CAPS, stype = G["ROWS"], G["CAPS"], G["stype"]
    Fcap = [sum(1 for i, o in enumerate(G["sh_orbits"])
                if len(o) == 1 and stype[i] == q) for q in range(11)]
    profs = G["profiles"]

    allcov = sorted(set().union(*(d["cov"] for d in fd), *(d["cov"] for d in fa)))
    shmap = {s: i for i, s in enumerate(allcov)}
    byorb = [[] for _ in allcov]
    for u, d in enumerate(fd):
        for s in d["cov"]:
            byorb[shmap[s]].append(u + 1)
    for j, d in enumerate(fa):
        for s in d["cov"]:
            byorb[shmap[s]].append(N + j + 1)

    if base_true is not None:
        wval = {i: False for i in range(1, N + M + 1)}
        for v in base_true:
            wval[v] = True
        C = IndepCircuit(N + M, witness_vals=wval)
    else:
        C = IndepCircuit(N + M)

    for lst in byorb:
        for a in range(len(lst)):
            for b in range(a + 1, len(lst)):
                C.add_clause(-lst[a], -lst[b])

    T = C.newvar(True if C.wval is not None else None)
    C.add_clause(T)

    free_orbs = sorted(set().union(*(d["cov"] for d in fa)))
    cover = {s: [] for s in allcov}
    for u, d in enumerate(fd):
        for s in d["cov"]:
            cover[s].append(u + 1)
    for j, d in enumerate(fa):
        for s in d["cov"]:
            cover[s].append(N + j + 1)
    free_by_type = [[] for _ in range(11)]
    for s in free_orbs:
        free_by_type[stype[s]].append(s)

    hvar = {}
    for s in free_orbs:
        hv_val = (not any(C.lit_val(v) for v in cover[s])) if C.wval is not None else None
        hv = C.newvar(hv_val)
        hvar[s] = hv
        covs = cover[s]
        for v in covs:
            C.add_clause(-hv, -v)
        C.add_clause(hv, *covs)

    bytype_f = [[] for _ in range(15)]
    bytype_w = [[] for _ in range(15)]
    for u, d in enumerate(fd):
        bytype_f[d["p"]].append(u + 1)
    for j, d in enumerate(fa):
        bytype_w[d["p"]].append(N + j + 1)

    X = []
    for p in range(15):
        F = C.add_many(bytype_f[p]) if bytype_f[p] else []
        W = C.add_many(bytype_w[p]) if bytype_w[p] else []
        W2 = [None] + W if W else []
        Xp = C.add_bits(F, W2)
        if bytype_f[p]:
            assert all(b is not None for b in Xp)
        else:
            assert Xp[0] is None and all(b is not None for b in Xp[1:])
        X.append(Xp)

    for q in range(11):
        Nq = len(free_by_type[q])
        assert Fcap[q] - CAPS[q] + 2 * Nq == 0
        arr = []
        for u in range(N):
            w = fd[u]["fcv"][q]
            if w:
                arr.extend([u + 1] * w)
        for s in free_by_type[q]:
            arr.extend([-hvar[s]] * 2)
        lhs_bits = C.add_many(arr)
        rhsc = weighted_sum_bits(C, X, ROWS[q][:15])
        rhs_bits = C.add_bits(rhsc, const_lit_bits(Fcap[q] - CAPS[q] + 2 * Nq, T))
        enforce_le_bits(C, lhs_bits, rhs_bits)
        enforce_le_bits(C, rhs_bits, lhs_bits)

    KV = [profile_kvec(x, ROWS, CAPS) for x in profs]
    Kmax = [max(k[q] for k in KV) for q in range(11)]
    clauses = list(C.clauses)
    nv = C.nv
    hq = [[hvar[s] for s in free_by_type[q]] for q in range(11)]
    pref_top = {}
    for q in range(11):
        ins = hq[q]
        n = len(ins)
        Kb = min(Kmax[q] + 1, n)
        if Kb <= 0:
            continue
        if C.wval is not None:
            hvals = [C.wval[v] for v in ins]
        c = [None] * (n + 1)
        for i in range(1, n + 1):
            c[i] = [None] * (min(i, Kb) + 1)
            for j in range(1, min(i, Kb) + 1):
                nv += 1
                c[i][j] = nv
                if C.wval is not None:
                    C.wval[nv] = (sum(hvals[:i]) >= j)
        for i in range(1, n + 1):
            xv = ins[i - 1]
            for j in range(1, min(i, Kb) + 1):
                z = c[i][j]
                if j == 1:
                    clauses.append([-xv, z])
                if i > 1:
                    if j <= min(i - 1, Kb):
                        clauses.append([-c[i - 1][j], z])
                    if j >= 2 and j - 1 <= min(i - 1, Kb):
                        clauses.append([-c[i - 1][j - 1], -xv, z])
        for j in range(1, min(n, Kb) + 1):
            pref_top[(q, j)] = c[n][j]

    prefix_clauses = list(clauses)
    prefix_nv = nv
    assert prefix_nv == 166875 and len(prefix_clauses) == 699322
    wval_prefix = dict(C.wval) if C.wval is not None else None

    sels = []
    nq = [len(free_by_type[q]) for q in range(11)]
    for x in profs:
        nv += 1
        s = nv
        sels.append(s)
        clauses.extend(selector_clauses(X, x, s))
        kv = profile_kvec(x, ROWS, CAPS)
        for q in range(11):
            j = kv[q] + 1
            if j > nq[q]:
                continue
            assert (q, j) in pref_top
            clauses.append([-s, -pref_top[(q, j)]])
    clauses.append(sels)
    assert len(sels) == 4398 and sels[0] == 166876 and sels[-1] == 171273
    assert nv == EXPECTED_CNF_VARS and len(clauses) == EXPECTED_CNF_CLAUSES
    return dict(
        clauses=clauses, nv=nv, sels=sels,
        prefix_clauses=prefix_clauses, prefix_nv=prefix_nv,
        X=X, hvar=hvar, hq=hq, pref_top=pref_top,
        free_by_type=free_by_type, Kmax=Kmax, wval_prefix=wval_prefix,
    )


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


def stream_cnf_sha_and_write(clauses, nv, path):
    h = hashlib.sha256()
    total = 0
    header = f"p cnf {nv} {len(clauses)}\n".encode("ascii")
    h.update(header)
    with open(path, "wb") as f:
        f.write(header)
        total += len(header)
        chunk = []
        for cl in clauses:
            chunk.append(" ".join(map(str, cl)) + " 0\n")
            if len(chunk) >= 4096:
                blob = "".join(chunk).encode("ascii")
                h.update(blob)
                f.write(blob)
                total += len(blob)
                chunk.clear()
        if chunk:
            blob = "".join(chunk).encode("ascii")
            h.update(blob)
            f.write(blob)
            total += len(blob)
    return h.hexdigest(), total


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
        self.units = [lits[off[ci]] for ci in range(ncl) if off[ci + 1] - off[ci] == 1]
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

        for l in self.units:
            assign(l)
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


def make_planted_code(G):
    fd, fa = G["fixed_data"], G["free_adm"]
    N, M = len(fd), len(fa)
    rng = random.Random(20261222)
    f_order = list(range(N))
    w_order = list(range(M))
    rng.shuffle(f_order)
    rng.shuffle(w_order)
    by_p_f = [[] for _ in range(15)]
    by_p_w = [[] for _ in range(15)]
    for u in f_order:
        by_p_f[fd[u]["p"]].append(u)
    for j in w_order:
        by_p_w[fa[j]["p"]].append(j)

    used = set()
    sf = []
    sw = []
    for p in range(15):
        for u in by_p_f[p]:
            sh = set(shadows_of(fd[u]["w"]))
            if not (sh & used):
                sf.append(u)
                used |= sh
                break
        for j in by_p_w[p]:
            ss = set(shadows_of(fa[j]["o"][0])) | set(shadows_of(fa[j]["o"][1]))
            if not (ss & used):
                sw.append(j)
                used |= ss
                break
    sf_set = set(sf)
    sw_set = set(sw)
    for u in f_order:
        if u in sf_set:
            continue
        sh = set(shadows_of(fd[u]["w"]))
        if not (sh & used):
            sf.append(u)
            sf_set.add(u)
            used |= sh
    for j in w_order:
        if j in sw_set:
            continue
        ss = set(shadows_of(fa[j]["o"][0])) | set(shadows_of(fa[j]["o"][1]))
        if not (ss & used):
            sw.append(j)
            sw_set.add(j)
            used |= ss

    words = [fd[u]["w"] for u in sf] + [w for j in sw for w in fa[j]["o"]]
    assert len(words) == len(sf) + 2 * len(sw)
    wset = set(words)
    assert len(wset) == len(words)
    for w in words:
        assert act_g(w) in wset
    sh_raw = set()
    for w in words:
        for s in shadows_of(w):
            assert s not in sh_raw
            sh_raw.add(s)
    assert sh_raw == used
    x0 = [0] * 15
    for u in sf:
        x0[fd[u]["p"]] += 1
    for j in sw:
        x0[fa[j]["p"]] += 2
    assert sum(x0) == len(words)
    types_covered = sum(1 for v in x0 if v > 0)
    assert len(words) >= 300 and types_covered == 15
    return dict(words=words, wset=wset, sf=sf_set, sw=sw_set, x0=tuple(x0),
                sh_raw=sh_raw)


def run_controls(G, enc, planted):
    fd, fa = G["fixed_data"], G["free_adm"]
    N, M = len(fd), len(fa)
    ROWS, CAPS = G["ROWS"], G["CAPS"]
    prefix_clauses = enc["prefix_clauses"]
    X = enc["X"]
    pref_top = enc["pref_top"]
    free_by_type = enc["free_by_type"]
    nq = [len(free_by_type[q]) for q in range(11)]
    wval = enc["wval_prefix"]
    x0 = planted["x0"]
    print(f"Planted randomized C2-invariant code: {len(planted['words'])} words "
          f"({len(planted['sf'])} fixed + {len(planted['sw'])} free orbits), "
          f"{sum(1 for v in x0 if v > 0)}/15 types, {len(planted['sh_raw'])}/8008 "
          f"pairwise-disjoint raw shadows [OK]")

    # Direct assignment satisfaction of the exact 699,322-clause prefix.
    assert wval is not None
    bad = clauses_satisfied_by_wval(prefix_clauses, wval)
    assert bad == 0, f"prefix witness failed {bad} clauses"
    for p in range(15):
        valp = sum((1 << b) for b, lit in enumerate(X[p])
                   if lit is not None and wval[abs(lit)])
        assert valp == x0[p], (p, valp, x0[p])
    # True hole counts from planted covered shadow orbits.
    cov_orbs = set()
    for u in planted["sf"]:
        cov_orbs |= fd[u]["cov"]
    for j in planted["sw"]:
        cov_orbs |= fa[j]["cov"]
    true_hq = [sum(1 for s in free_by_type[q] if s not in cov_orbs) for q in range(11)]
    kv0 = profile_kvec(x0, ROWS, CAPS)
    for q in range(11):
        assert true_hq[q] <= kv0[q], (q, true_hq[q], kv0[q])
    print(f"Exact prefix direct assignment satisfaction: 699,322/699,322 clauses "
          f"satisfied; X bits decode planted profile x0={list(x0)}; "
          f"true_hq={true_hq}, kvec(x0)={list(kv0)} [OK]")

    # Positive control: fresh selector for planted x0 + conditional counter
    # bounds, unit [S], direct assignment satisfaction and conflict-free UP.
    S = enc["nv"] + 1
    sel_cl = selector_clauses(X, x0, S)
    for q in range(11):
        j = kv0[q] + 1
        if j <= nq[q] and (q, j) in pref_top:
            sel_cl.append([-S, -pref_top[(q, j)]])
    pos_cnf = prefix_clauses + sel_cl + [[S]]
    wpos = dict(wval)
    wpos[S] = True
    bad = clauses_satisfied_by_wval(pos_cnf, wpos)
    assert bad == 0, f"positive selector witness failed {bad} clauses"
    base_ass = [(u + 1) if u in planted["sf"] else -(u + 1) for u in range(N)]
    base_ass += [(N + j + 1) if j in planted["sw"] else -(N + j + 1) for j in range(M)]
    Fpos = FastCNF(pos_cnf, S)
    val, conflict = Fpos.propagate(base_ass)
    assert not conflict, "Positive control UP conflicted"
    assert val[S] == 1
    for p in range(15):
        valp = 0
        for b, lit in enumerate(X[p]):
            if lit is None:
                continue
            vv = val[abs(lit)]
            bit = (vv == 1) if lit > 0 else (vv == 2)
            if bit:
                valp |= (1 << b)
        assert valp == x0[p], (p, valp, x0[p])
    print(f"Positive control: exact prefix + fresh selector S={S} + [S] "
          f"({len(pos_cnf)} clauses) 100% assignment-satisfied and UP "
          f"conflict-free, decodes X=x0 [OK]")

    # Corrupted negative controls via direct unit propagation.
    pos_used = {u + 1 for u in planted["sf"]} | {N + j + 1 for j in planted["sw"]}

    # 1. drop_fixed
    drop_f = next(iter(sorted(planted["sf"])))
    ass = list(base_ass)
    ass[drop_f] = -(drop_f + 1)
    _, conf = Fpos.propagate(ass)
    assert conf, "drop_fixed did not conflict"
    print(f"Negative 1/5 drop_fixed (var {drop_f + 1}) -> UP conflict [OK]")

    # 2. drop_free
    drop_w = next(iter(sorted(planted["sw"])))
    ass = list(base_ass)
    ass[N + drop_w] = -(N + drop_w + 1)
    _, conf = Fpos.propagate(ass)
    assert conf, "drop_free did not conflict"
    print(f"Negative 2/5 drop_free (var {N + drop_w + 1}) -> UP conflict [OK]")

    # 3. add_conflict_fixed
    conf_f = None
    for u in range(N):
        if u in planted["sf"]:
            continue
        sh = set(shadows_of(fd[u]["w"]))
        if sh & planted["sh_raw"]:
            conf_f = u
            break
    assert conf_f is not None
    ass = list(base_ass)
    ass[conf_f] = conf_f + 1
    _, conf = Fpos.propagate(ass)
    assert conf, "add_conflict_fixed did not conflict"
    print(f"Negative 3/5 add_conflict_fixed (var {conf_f + 1}) -> UP conflict [OK]")

    # 4. add_conflict_free
    conf_w = None
    for j in range(M):
        if j in planted["sw"]:
            continue
        ss = set(shadows_of(fa[j]["o"][0])) | set(shadows_of(fa[j]["o"][1]))
        if ss & planted["sh_raw"]:
            conf_w = j
            break
    assert conf_w is not None
    ass = list(base_ass)
    ass[N + conf_w] = N + conf_w + 1
    _, conf = Fpos.propagate(ass)
    assert conf, "add_conflict_free did not conflict"
    print(f"Negative 4/5 add_conflict_free (var {N + conf_w + 1}) -> UP conflict [OK]")

    # 5. perturb_profile (+1 on a positive type) under forced planted base.
    p_pert = max(range(15), key=lambda p: (x0[p], -p))
    xp = list(x0)
    xp[p_pert] += 1
    S2 = S + 1
    sel_xp = selector_clauses(X, tuple(xp), S2)
    pos_xp = prefix_clauses + sel_xp + [[S2]]
    Fxp = FastCNF(pos_xp, S2)
    _, conf = Fxp.propagate(base_ass)
    assert conf, "perturb_profile did not conflict"
    print(f"Negative 5/5 perturb_profile x[{p_pert}]: {x0[p_pert]}->{xp[p_pert]} "
          f"-> UP conflict [OK]")
    print("ALL DENSE PLANTED CONTROLS PASSED [OK]")


# ============================================================================
# Main verification
# ============================================================================


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--mini-drat", required=True, help="path to compiled mini_drat binary")
    args = ap.parse_args()
    t0 = time.time()

    print("=" * 72)
    print("(a) RAW MULTISETS, 18 GLOBAL ROWS/CAPS (ALL DERIVED INLINE), 4,398 PROFILES")
    print("=" * 72)
    W7, W6, W5, ROWS, CAPS, profs, n_states = derive_rows_caps_and_profiles()
    print(f"Raw multisets: |W7|={len(W7)}, |W6|={len(W6)}, |W5|={len(W5)} [OK]")
    print(f"All 18 global rows/caps derived inline from raw multisets "
          f"(marked-pair states={n_states}, max L15=123, L16=40, L17=25) [OK]")
    print(f"Exact rational Gauss-Jordan profiles: {len(profs)} [OK]")

    print("\n" + "=" * 72)
    print("(b) C_2(2^3,1^5) ORBITS FROM RAW MULTISETS")
    print("=" * 72)
    G = build_raw_universe(W7, W6)
    G["ROWS"], G["CAPS"], G["profiles"] = ROWS, CAPS, profs
    print("Orbits: 968 fixed words, 7,680 admissible free 2-orbits, 1,560 "
          "colliding; 520 fixed shadows, 3,744 free shadow orbits; "
          "0 free->fixed collisions [OK]")

    planted = make_planted_code(G)

    print("\n" + "=" * 72)
    print("(c) BYTE-FOR-BYTE CNF REBUILD + DENSE CONTROLS")
    print("=" * 72)
    tmpdir = tempfile.mkdtemp(prefix="c2_2e3_1769_replay_")
    try:
        # Witness-aware build still emits the exact same CNF bytes.
        base_true = [u + 1 for u in planted["sf"]] + [
            len(G["fixed_data"]) + j + 1 for j in planted["sw"]]
        enc = build_group_cnf(G, base_true=base_true)
        cnf_path = os.path.join(tmpdir, "strong_group4398.cnf")
        sha, nbytes = stream_cnf_sha_and_write(enc["clauses"], enc["nv"], cnf_path)
        assert enc["nv"] == EXPECTED_CNF_VARS
        assert len(enc["clauses"]) == EXPECTED_CNF_CLAUSES
        assert nbytes == EXPECTED_CNF_BYTES, nbytes
        assert sha == EXPECTED_CNF_SHA, sha
        print(f"strong_group4398.cnf rebuilt byte-for-byte: vars={enc['nv']}, "
              f"clauses={len(enc['clauses'])}, bytes={nbytes}")
        print(f"SHA-256={sha} [EXACT MATCH]")
        print(f"Selectors {enc['sels'][0]}..{enc['sels'][-1]} "
              f"({len(enc['sels'])} profiles), final disjunction length "
              f"{len(enc['clauses'][-1])} [OK]")

        run_controls(G, enc, planted)
        del enc["clauses"]
        enc["prefix_clauses"] = None
        del enc["prefix_clauses"]

        print("\n" + "=" * 72)
        print("(d) PASS2 ARCHIVE + mini_drat VERIFICATION (0 RAT REQUIRED)")
        print("=" * 72)
        arch_path = os.path.join(HERE, "certs", "pass2_trimmed.drat.xz")
        assert os.path.getsize(arch_path) == EXPECTED_XZ_BYTES
        arch_sha = sha256_file(arch_path)
        assert arch_sha == EXPECTED_XZ_SHA, arch_sha
        print(f"Archive certs/pass2_trimmed.drat.xz: {EXPECTED_XZ_BYTES} bytes, "
              f"SHA-256={arch_sha} [OK]")
        drat_path = os.path.join(tmpdir, "pass2_trimmed.drat")
        h = hashlib.sha256()
        total = 0
        lines = 0
        with lzma.open(arch_path, "rb") as fin, open(drat_path, "wb") as fout:
            while True:
                chunk = fin.read(1 << 20)
                if not chunk:
                    break
                h.update(chunk)
                lines += chunk.count(b"\n")
                total += len(chunk)
                fout.write(chunk)
        drat_sha = h.hexdigest()
        assert total == EXPECTED_DRAT_BYTES, total
        assert lines == EXPECTED_DRAT_LINES, lines
        assert drat_sha == EXPECTED_DRAT_SHA, drat_sha
        print(f"Decompressed pass2_trimmed.drat: {total} bytes, {lines} lines, "
              f"SHA-256={drat_sha} [OK]")

        t1 = time.time()
        proc = subprocess.run([args.mini_drat, cnf_path, drat_path],
                              capture_output=True, text=True, timeout=1200)
        out = (proc.stdout or "") + (proc.stderr or "")
        assert proc.returncode == 0, f"mini_drat failed rc={proc.returncode}: {out}"
        m = re.search(r"MINI_DRAT_VERIFIED steps=(\d+) rup=(\d+) rat=(\d+) del=(\d+)", out)
        assert m, f"mini_drat output unparseable: {out}"
        steps, rup, rat, dele = map(int, m.groups())
        assert rat == 0, f"mini_drat reported nonzero RAT={rat}"
        assert steps > 0 and rup > 0
        print(f"mini_drat: {out.strip()} (rc=0, rat==0) [{time.time()-t1:.1f}s] [OK]")
        print(f"\nALL C2(2^3,1^5) CHECKS PASSED in {time.time()-t0:.2f}s")
    finally:
        for name in os.listdir(tmpdir):
            try:
                os.remove(os.path.join(tmpdir, name))
            except OSError:
                pass
        try:
            os.rmdir(tmpdir)
        except OSError:
            pass


if __name__ == "__main__":
    main()
