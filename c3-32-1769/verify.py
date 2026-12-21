#!/usr/bin/env python3
"""
Standalone zero-pickle stdlib-only replay for the C_3(3^2,1^5)-invariant
M(11,7) = 1769 elimination.

Everything is rebuilt from raw multisets W_7 / W_6 / W_5:
  (a) 18 global rows/caps and all 4,398 size-1,769 profiles (exact rational Gauss-Jordan);
  (b) C_3(3^2,1^5) orbits (fixed words/shadows, admissible/colliding free orbits);
  (c) byte-for-byte rebuild of group_4398.cnf and SHA-256 check;
  (d) decompression + mini_drat verification of the trimmed pure-RUP DRAT proof;
  (e) dense planted positive + adversarial negative controls via direct unit
      propagation / assignment satisfaction (no external SAT solver).
"""
import argparse
import hashlib
import lzma
import os
import random
import re
import subprocess
import sys
import tempfile
import time
from collections import deque
from fractions import Fraction
from itertools import combinations

HERE = os.path.dirname(os.path.abspath(__file__))
EXPECTED_CNF_SHA = "1bc0042b4d552810cc8bcba2893eccd1adcdf1e1e5e557715d9762bfa505ef0f"
EXPECTED_PROOF_XZ_SHA = "2f0560ca6f2a01714b550919aff8590da206f2a31effcfb1bdbdbfbcbbd3c342"
EXPECTED_PROOF_RAW_SHA = "eb6fd070c88dace2d60eed3fc80f64693a43b6a815ba390ea2fe2fe91f800c61"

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
G_PERM = [1, 2, 0, 4, 5, 3, 6, 7, 8, 9, 10]


def sha256_file(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def mtype(w):
    return tuple(sorted((v for v in w if v > 0), reverse=True))


def gen_multisets(deg, k=11):
    out = []

    def rec(idx, rem, cur):
        if idx == k - 1:
            out.append(tuple(cur + [rem]))
            return
        for v in range(rem + 1):
            rec(idx + 1, rem - v, cur + [v])

    rec(0, deg, [])
    return out


def shadows(w):
    res = []
    for i, v in enumerate(w):
        if v > 0:
            z = list(w)
            z[i] -= 1
            res.append(tuple(z))
    return res


def act(w):
    out = [0] * 11
    for i, v in enumerate(w):
        out[G_PERM[i]] = v
    return tuple(out)


def orbit(w):
    orb = [w]
    u = act(w)
    while u != w:
        orb.append(u)
        u = act(u)
    return tuple(orb)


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


# ============================================================================
# Independent circuit / grouped selector encoder
# ============================================================================


class Circuit:
    def __init__(self, top):
        self.nv = top
        self.clauses = []
        self.none_none_hits = 0

    def newvar(self):
        self.nv += 1
        return self.nv

    def add_clause(self, *lits):
        for l in lits:
            assert isinstance(l, int) and l != 0 and abs(l) <= self.nv, f"bad lit {l}"
        self.clauses.append(list(lits))

    def xor(self, a, b):
        z = self.newvar()
        self.add_clause(a, b, -z)
        self.add_clause(-a, -b, -z)
        self.add_clause(a, -b, z)
        self.add_clause(-a, b, z)
        return z

    def and_(self, a, b):
        z = self.newvar()
        self.add_clause(-a, -b, z)
        self.add_clause(a, -z)
        self.add_clause(b, -z)
        return z

    def or_(self, a, b):
        z = self.newvar()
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
        assert all(x is not None for x in bits[0])
        return list(bits[0])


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
    z = C.newvar()
    C.add_clause(-a, -b, z)
    C.add_clause(a, b, z)
    C.add_clause(a, -b, -z)
    C.add_clause(-a, b, -z)
    return ("lit", z)


def mk_and(C, state, lit):
    assert lit is not None
    if state[0] == "false":
        return state
    if state[0] == "true":
        return ("lit", lit)
    z = C.newvar()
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


def enforce_eq_bits(C, A, B):
    enforce_le_bits(C, A, B)
    enforce_le_bits(C, B, A)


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


def build_shared_independent(fixed_data, free_adm, stype, ROWS, CAPS, Fcap):
    N = len(fixed_data)
    M = len(free_adm)
    allcov = sorted(set().union(*(d["cov"] for d in fixed_data), *(d["cov"] for d in free_adm)))
    shmap = {s: i for i, s in enumerate(allcov)}
    byorb = [[] for _ in allcov]
    for u, d in enumerate(fixed_data):
        for s in d["cov"]:
            byorb[shmap[s]].append(u + 1)
    for j, d in enumerate(free_adm):
        for s in d["cov"]:
            byorb[shmap[s]].append(N + j + 1)

    base = []
    for lst in byorb:
        assert len(lst) == len(set(lst))
        for a in range(len(lst)):
            for b in range(a + 1, len(lst)):
                base.append([-lst[a], -lst[b]])

    bytype_f = [[] for _ in range(15)]
    bytype_w = [[] for _ in range(15)]
    for u, d in enumerate(fixed_data):
        bytype_f[d["p"]].append(u + 1)
    for j, d in enumerate(free_adm):
        bytype_w[d["p"]].append(N + j + 1)

    free_orbs = sorted(set().union(*(d["cov"] for d in free_adm)))
    cover = {s: [] for s in allcov}
    for u, d in enumerate(fixed_data):
        for s in d["cov"]:
            cover[s].append(u + 1)
    for j, d in enumerate(free_adm):
        for s in d["cov"]:
            cover[s].append(N + j + 1)

    free_by_type = [[] for _ in range(11)]
    for s in free_orbs:
        free_by_type[stype[s]].append(s)

    C = Circuit(N + M)
    C.clauses.extend(base)
    T = C.newvar()
    C.add_clause(T)

    hvar = {}
    for s in free_orbs:
        hv = C.newvar()
        hvar[s] = hv
        covs = cover[s]
        for v in covs:
            C.add_clause(-hv, -v)
        C.add_clause(hv, *covs)

    X = []
    for p in range(15):
        F = C.add_many(bytype_f[p]) if bytype_f[p] else []
        W = C.add_many(bytype_w[p]) if bytype_w[p] else []
        W3 = C.add_bits(W, [None] + W) if W else []
        Xp = C.add_bits(F, W3)
        assert all(b is not None for b in Xp)
        X.append(Xp)

    for q in range(11):
        Nq = len(free_by_type[q])
        arr = []
        for u in range(N):
            w = fixed_data[u]["fcv"][q]
            if w:
                arr.extend([u + 1] * w)
        for s in free_by_type[q]:
            arr.extend([-hvar[s]] * 3)
        lhs_bits = C.add_many(arr)
        rhsc = weighted_sum_bits(C, X, ROWS[q][:15])
        const_val = Fcap[q] - CAPS[q] + 3 * Nq
        assert const_val == 0
        rhs_bits = C.add_bits(rhsc, const_lit_bits(const_val, T))
        enforce_eq_bits(C, lhs_bits, rhs_bits)

    return C, X, T, hvar, base, bytype_f, bytype_w


def add_profile_selectors(C_clauses, nv, X, profiles):
    clauses = list(C_clauses)
    sels = []
    for x in profiles:
        nv += 1
        s = nv
        sels.append(s)
        for p in range(15):
            assert x[p] < (1 << len(X[p]))
            for bit, b in enumerate(X[p]):
                assert b is not None
                if (x[p] >> bit) & 1:
                    clauses.append([-s, b])
                else:
                    clauses.append([-s, -b])
    clauses.append(sels)
    return clauses, nv, sels


# ============================================================================
# Stdlib-only unit propagation / assignment satisfaction
# ============================================================================


class PreparedCNF:
    def __init__(self, clauses, maxvar):
        self.maxvar = maxvar
        self.clauses = []
        for cl in clauses:
            seen = set()
            out = []
            taut = False
            for l in cl:
                if -l in seen:
                    taut = True
                    break
                if l not in seen:
                    seen.add(l)
                    out.append(l)
            if taut:
                continue
            assert out, "empty clause in CNF"
            self.clauses.append(tuple(out))
        self.occ = [[] for _ in range(2 * (maxvar + 1))]
        for ci, cl in enumerate(self.clauses):
            for l in cl:
                self.occ[(abs(l) << 1) | (1 if l > 0 else 0)].append(ci)
        self.unit_lits = [cl[0] for cl in self.clauses if len(cl) == 1]

    def propagate(self, assumptions):
        val = [0] * (self.maxvar + 1)
        rem = [len(cl) for cl in self.clauses]
        q = deque()
        conflict = False

        def assign(l):
            nonlocal conflict
            v = abs(l)
            want = 1 if l > 0 else -1
            if val[v] == want:
                return
            if val[v] == -want:
                conflict = True
                return
            val[v] = want
            q.append(l)

        for l in assumptions:
            assign(l)
        for l in self.unit_lits:
            assign(l)
        while q and not conflict:
            l = q.popleft()
            nl = -l
            idx = (abs(nl) << 1) | (1 if nl > 0 else 0)
            for ci in self.occ[idx]:
                rem[ci] -= 1
                if rem[ci] == 0:
                    conflict = True
                    break
                if rem[ci] == 1:
                    cl = self.clauses[ci]
                    unassigned = None
                    sat = False
                    for lit in cl:
                        vv = val[abs(lit)]
                        if vv == 0:
                            unassigned = lit
                        elif (lit > 0 and vv == 1) or (lit < 0 and vv == -1):
                            sat = True
                            break
                    if not sat:
                        if unassigned is None:
                            conflict = True
                            break
                        assign(unassigned)
        return val, conflict

    def all_clauses_satisfied(self, val):
        for cl in self.clauses:
            sat = False
            for lit in cl:
                vv = val[abs(lit)]
                if (lit > 0 and vv == 1) or (lit < 0 and vv == -1):
                    sat = True
                    break
            if not sat:
                return False, cl
        return True, None


def forced_selector_mismatch(val, X, profile):
    """Return a (p, bit) witnessing that selector profile is contradicted by
    forced X bits, or None if profile matches all forced X bits.
    A mismatch means UP derives -s from a gated clause (-s, +/-b).
    """
    for p in range(15):
        for bit, b in enumerate(X[p]):
            fb = val[b]
            assert fb in (1, -1), f"X[{p}] bit {bit} not forced by UP"
            pbit = (profile[p] >> bit) & 1
            if (fb == 1) != bool(pbit):
                return (p, bit)
    return None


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
    W7 = gen_multisets(7, 11)
    W6 = gen_multisets(6, 11)
    W5 = gen_multisets(5, 11)
    assert (len(W7), len(W6), len(W5)) == (19448, 8008, 3003)
    print(f"Raw multisets: |W7|={len(W7)}, |W6|={len(W6)}, |W5|={len(W5)} [OK]")

    cnt7 = [0] * 15
    hits6 = [[0] * 15 for _ in range(11)]
    for w in W7:
        p = P7I[mtype(w)]
        cnt7[p] += 1
        for z in shadows(w):
            hits6[P6I[mtype(z)]][p] += 1
    ROWS = []
    for q in range(11):
        row = []
        for p in range(15):
            assert hits6[q][p] % cnt7[p] == 0
            row.append(hits6[q][p] // cnt7[p])
        ROWS.append(row)
    CAPS = [sum(1 for z in W6 if P6I[mtype(z)] == q) for q in range(11)]

    for resid, outside, mult in [
        ((4, 1), False, 5),
        ((3, 2), False, 5),
        ((3, 2), True, 4),
        ((2, 2, 1), False, 5),
    ]:
        cnt_p = [0] * 15
        for w in W7:
            p = P7I[mtype(w)]
            nz = [i for i, v in enumerate(w) if v > 0]
            for i, j in combinations(nz, 2):
                if outside and not (w[i] == 1 and w[j] == 1):
                    continue
                z = list(w)
                z[i] -= 1
                z[j] -= 1
                if mtype(z) == resid:
                    cnt_p[p] += 1
        row = []
        for p in range(15):
            assert cnt_p[p] % cnt7[p] == 0
            row.append(cnt_p[p] // cnt7[p])
        ROWS.append(row)
        CAPS.append(sum(1 for u in W5 if mtype(u) == resid) * mult)

    ROLES = [
        ("a", 6, (4, 1)), ("c", 9, (3, 2)), ("e", 9, (3, 1)), ("g", 10, (3, 1)),
        ("H", 7, (3, 3)), ("B", 3, (5, 1)), ("F", 5, (4, 2)), ("I", 8, (3, 2)),
        ("C", 2, (5, 2)), ("D", 4, (4, 3)), ("P", 5, (4, 1)),
    ]
    role_global_coeff = [[0] * 15 for _ in range(11)]
    for w in W7:
        p = P7I[mtype(w)]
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
        shs = {z for z in W6 if mtype(z) == stp and z[0] == z0 and z[1] == z1}
        assert len(shs) == cap_exp
        for r_idx, (_, rp, (m0, m1)) in enumerate(ROLES):
            ws = [w for w in W7 if P7I[mtype(w)] == rp and w[0] == m0 and w[1] == m1]
            hits = {len(set(shadows(w)) & shs) for w in ws}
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
    assert CAPS == [11, 110, 110, 495, 55, 990, 1320, 165, 1980, 2310, 462, 550, 550, 440, 2475, 1122, 4400, 2750]
    assert ROWS[16] == [0, 0, 1, 2, 1, 2, 3, 4, 2, 5, 8, 0, 0, 0, 0]
    assert ROWS[17] == [0, 0, 1, 2, 1, 2, 3, 2, 2, 3, 4, 0, 0, 0, 0]
    print("18 global rows/caps re-derived from raw multisets [OK]")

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
    print(f"Exact rational Gauss-Jordan profiles: {len(profs)} / 4398 [OK]")

    print("\n" + "=" * 72)
    print("(b) C_3(3^2,1^5) ORBITS FROM RAW MULTISETS")
    print("=" * 72)
    sh_orb_of = {}
    sh_orbits = []
    for z in W6:
        if z in sh_orb_of:
            continue
        o = orbit(z)
        oid = len(sh_orbits)
        sh_orbits.append(o)
        for u in o:
            sh_orb_of[u] = oid
    stype = [P6I[mtype(o[0])] for o in sh_orbits]
    Fcap = [sum(1 for i, o in enumerate(sh_orbits) if len(o) == 1 and stype[i] == q) for q in range(11)]
    Ffree = [sum(1 for i, o in enumerate(sh_orbits) if len(o) == 3 and stype[i] == q) for q in range(11)]
    assert len(sh_orbits) == 2858 and sum(Fcap) == 283 and sum(Ffree) == 2575
    assert Fcap == [5, 20, 20, 30, 10, 60, 30, 12, 30, 45, 21]
    assert Ffree == [2, 30, 30, 155, 15, 310, 430, 51, 650, 755, 147]
    for q in range(11):
        assert Fcap[q] + 3 * Ffree[q] == CAPS[q]

    seen = set()
    fixed_w = []
    free_adm = []
    free_col = 0
    free_to_fixed_sh = 0
    for w in W7:
        if w in seen:
            continue
        o = orbit(w)
        for u in o:
            seen.add(u)
        if len(o) == 1:
            fixed_w.append(o[0])
        else:
            assert len(o) == 3
            su = set()
            bad = False
            for u in o:
                sh = set(shadows(u))
                if su & sh:
                    bad = True
                    break
                su |= sh
            if bad:
                free_col += 1
            else:
                cov = frozenset(sh_orb_of[z] for z in shadows(o[0]))
                for s in cov:
                    if len(sh_orbits[s]) == 1:
                        free_to_fixed_sh += 1
                assert len(su) == 3 * len(cov)
                free_adm.append({"o": o, "p": P7I[mtype(o[0])], "cov": cov})
    assert len(fixed_w) == 485 and len(free_adm) == 5443 and free_col == 878
    assert free_to_fixed_sh == 0
    A3 = [sum(1 for d in free_adm if d["p"] == p) for p in range(15)]
    assert A3 == [2, 20, 30, 105, 30, 270, 330, 135, 153, 1130, 645, 398, 1350, 782, 63]

    fixed_data = []
    for w in fixed_w:
        sh = shadows(w)
        cov = frozenset(sh_orb_of[z] for z in sh)
        sh_from_cov = set().union(*(set(sh_orbits[s]) for s in cov))
        assert sh_from_cov == set(sh)
        fcv = [0] * 11
        for so in cov:
            if len(sh_orbits[so]) == 1:
                fcv[stype[so]] += 1
        fixed_data.append({"w": w, "p": P7I[mtype(w)], "cov": cov, "fcv": fcv})
    fcap_ptype = [sum(1 for d in fixed_data if d["p"] == p) for p in range(15)]
    assert fcap_ptype == [5, 20, 20, 30, 20, 60, 30, 30, 30, 60, 45, 30, 30, 60, 15]
    touched_free = set().union(*(d["cov"] for d in free_adm))
    free_sh = {i for i, o in enumerate(sh_orbits) if len(o) == 3}
    assert touched_free == free_sh
    touched_fixed = set().union(*(d["cov"] for d in fixed_data))
    fixed_sh = {i for i, o in enumerate(sh_orbits) if len(o) == 1}
    assert fixed_sh <= touched_fixed
    print("Orbits: 485 fixed words, 5443 admissible free, 878 colliding, "
          "283 fixed shadows, 2575 free shadow orbits, 0 free->fixed [OK]")

    print("\n" + "=" * 72)
    print("(c) GROUPED SELECTOR CNF REBUILD (SHA-256)")
    print("=" * 72)
    t1 = time.time()
    C_shared, X, T, hvar, base, bytype_f, bytype_w = build_shared_independent(
        fixed_data, free_adm, stype, ROWS, CAPS, Fcap
    )
    assert C_shared.nv == 115575
    assert len(C_shared.clauses) == 512734
    assert C_shared.none_none_hits == 7
    print(f"Shared base CNF: nv={C_shared.nv}, clauses={len(C_shared.clauses)}, "
          f"add_bits(None,None) hits={C_shared.none_none_hits} in {time.time()-t1:.2f}s")
    for p in range(15):
        mx = max(x[p] for x in profs)
        cap_p = fcap_ptype[p] + 3 * A3[p]
        assert mx < (1 << len(X[p])) and cap_p < (1 << len(X[p]))
        assert all(b is not None for b in X[p])

    clauses_4398, nv_4398, sels_4398 = add_profile_selectors(C_shared.clauses, C_shared.nv, X, profs)
    assert nv_4398 == 119973 and len(clauses_4398) == 1277987
    assert len(sels_4398) == 4398 and len(clauses_4398[-1]) == 4398

    tmpdir = tempfile.mkdtemp(prefix="c3_32_1769_replay_")
    try:
        cnf_path = os.path.join(tmpdir, "group_4398.cnf")
        with open(cnf_path, "w") as f:
            f.write(f"p cnf {nv_4398} {len(clauses_4398)}\n")
            for cl in clauses_4398:
                f.write(" ".join(map(str, cl)) + " 0\n")
        sha_cnf = sha256_file(cnf_path)
        print(f"Rebuilt group_4398.cnf: {os.path.getsize(cnf_path)} bytes, "
              f"nv={nv_4398}, clauses={len(clauses_4398)}")
        print(f"SHA-256 = {sha_cnf}")
        assert sha_cnf == EXPECTED_CNF_SHA, "group_4398.cnf SHA-256 mismatch!"
        print("Byte-for-byte group_4398.cnf SHA-256 match [OK]")

        print("\n" + "=" * 72)
        print("(d) DRAT PROOF DECOMPRESSION + mini_drat VERIFICATION")
        print("=" * 72)
        xz_path = os.path.join(HERE, "certs", "trimmed_group_4398.drat.xz")
        sha_xz = sha256_file(xz_path)
        assert sha_xz == EXPECTED_PROOF_XZ_SHA, "trimmed .drat.xz SHA-256 mismatch!"
        drat_path = os.path.join(tmpdir, "trimmed_group_4398.drat")
        with lzma.open(xz_path, "rb") as fin, open(drat_path, "wb") as fout:
            while True:
                chunk = fin.read(1 << 20)
                if not chunk:
                    break
                fout.write(chunk)
        sha_raw = sha256_file(drat_path)
        assert sha_raw == EXPECTED_PROOF_RAW_SHA, "decompressed DRAT SHA-256 mismatch!"
        print(f"Decompressed trimmed DRAT: {os.path.getsize(drat_path)} bytes, SHA-256 {sha_raw} [OK]")
        t2 = time.time()
        proc = subprocess.run(
            [args.mini_drat, cnf_path, drat_path],
            capture_output=True, text=True, timeout=120,
        )
        out = (proc.stdout or "") + (proc.stderr or "")
        print(f"mini_drat rc={proc.returncode} time={time.time()-t2:.2f}s: {out.strip()}")
        assert proc.returncode == 0, f"mini_drat failed rc={proc.returncode}: {out}"
        m = re.search(r"MINI_DRAT_VERIFIED steps=(\d+) rup=(\d+) rat=(\d+) del=(\d+)", out)
        assert m, f"mini_drat output not parsable: {out}"
        steps, rup, rat, dele = map(int, m.groups())
        assert (steps, rup, rat) == (151502, 35592, 0), (steps, rup, rat)
        print("mini_drat trimmed proof: steps=151502, rup=35592, rat=0 [OK]")

        print("\n" + "=" * 72)
        print("(e) DENSE PLANTED POSITIVE + CORRUPTED NEGATIVE CONTROLS")
        print("=" * 72)
        N = len(fixed_data)
        M = len(free_adm)
        W6_set = set(W6)
        W7_set = set(W7)
        rng = random.Random(42)
        f_order = list(range(N))
        w_order = list(range(M))
        rng.shuffle(f_order)
        rng.shuffle(w_order)
        used = set()
        sel_f = []
        sel_w = []
        for u in f_order:
            if len(sel_f) >= 40:
                break
            sh = set(shadows(fixed_data[u]["w"]))
            if not (sh & used):
                sel_f.append(u)
                used |= sh
        for j in w_order:
            if len(sel_w) >= 120:
                break
            sh = set()
            for w in free_adm[j]["o"]:
                sh.update(shadows(w))
            if not (sh & used):
                sel_w.append(j)
                used |= sh
        words = [fixed_data[u]["w"] for u in sel_f] + [w for j in sel_w for w in free_adm[j]["o"]]
        words_set = set(words)
        assert len(words) == len(words_set)
        assert all(w in W7_set and act(w) in words_set for w in words)
        raw_sh = set()
        for w in words:
            sw = set(shadows(w))
            assert sw <= W6_set and not (sw & raw_sh)
            raw_sh |= sw
        assert raw_sh == used
        x_plant = [0] * 15
        for w in words:
            x_plant[P7I[mtype(w)]] += 1
        x_plant = tuple(x_plant)
        assert sum(x_plant) == 400 and len(used) == 1733
        assert sum(1 for v in x_plant if v > 0) == 15
        print(f"Planted code: {len(sel_f)} fixed + {len(sel_w)} free orbits = "
              f"{sum(x_plant)} words, 15/15 types, {len(used)} disjoint raw shadows [OK]")

        x_dummy = profs[0]
        assert x_dummy != x_plant
        ysel = set(sel_f)
        wsel = set(sel_w)
        # base_ass index i corresponds to variable i+1 (0-indexed, typo-free):
        base_ass = [(u + 1) if u in ysel else -(u + 1) for u in range(N)] + [
            (N + j + 1) if j in wsel else -(N + j + 1) for j in range(M)
        ]
        assert all(abs(base_ass[i]) == i + 1 for i in range(N + M))

        # Only shared clauses needed for propagation; selector gates handled exactly.
        prep_shared = PreparedCNF(C_shared.clauses, C_shared.nv)
        val0, conflict0 = prep_shared.propagate(base_ass)
        assert not conflict0, "Planted base assignment gave shared-CNF UP conflict!"
        ok, bad_cl = prep_shared.all_clauses_satisfied(val0)
        assert ok, f"Planted assignment leaves shared clause unsatisfied: {bad_cl}"
        for p in range(15):
            rec = 0
            for bit, b in enumerate(X[p]):
                fb = val0[b]
                assert fb in (1, -1), f"X[{p}] bit {bit} unforced"
                rec |= (1 if fb == 1 else 0) << bit
            assert rec == x_plant[p], (p, rec, x_plant[p])
        for s, hv in hvar.items():
            is_uncovered = all(z not in used for z in sh_orbits[s])
            assert (val0[hv] == 1) == is_uncovered
        # Selector assignment: s_plant=True, s_dummy=False satisfies all gates + at-least-one.
        assert forced_selector_mismatch(val0, X, x_dummy) is not None
        assert forced_selector_mismatch(val0, X, x_plant) is None
        cl2, nv2, sels2 = add_profile_selectors(C_shared.clauses, C_shared.nv, X, [x_dummy, x_plant])
        assert nv2 == C_shared.nv + 2 and len(cl2) == len(C_shared.clauses) + 2 * sum(len(v) for v in X) + 1
        for s, prof, sval in [(sels2[0], x_dummy, False), (sels2[1], x_plant, True)]:
            for p in range(15):
                for bit, b in enumerate(X[p]):
                    lit = b if ((prof[p] >> bit) & 1) else -b
                    # gated clause (-s, lit) satisfied by this assignment?
                    gate_sat = (not sval) or (val0[abs(lit)] == (1 if lit > 0 else -1))
                    assert gate_sat
        assert sels2[1] in sels2 and sels2[0] in sels2
        print("Positive control: UP derives exact hvar + all 15 X[p]=x_plant; "
              "assignment satisfies shared CNF, both selector gate sets, at-least-one [OK]")

        # 10 adversarial profile-count perturbations (all refuted by UP on same val0)
        nz_types = [p for p in range(15) if x_plant[p] > 0][:5]
        assert len(nz_types) == 5
        pert_count = 0
        for p_pert in nz_types:
            for delta in (-1, 1):
                xp_bad = list(x_plant)
                xp_bad[p_pert] += delta
                xp_bad = tuple(xp_bad)
                assert forced_selector_mismatch(val0, X, x_dummy) is not None
                assert forced_selector_mismatch(val0, X, xp_bad) is not None
                pert_count += 1
        assert pert_count == 10
        print("Negative controls: 10/10 profile perturbations force -s on both selectors "
              "-> at-least-one UP conflict [OK]")

        # 4 corrupted base assignments using exact 0-indexed base_ass indices
        conflict_f = next(
            u for u in range(N)
            if u not in ysel and (set(shadows(fixed_data[u]["w"])) & used)
        )
        conflict_w = next(
            j for j in range(M)
            if j not in wsel
            and (set().union(*(shadows(w) for w in free_adm[j]["o"])) & used)
        )
        corruptions = [
            ("drop_fixed", sel_f[0]),
            ("add_conflict_fixed", conflict_f),
            ("drop_free", N + sel_w[0]),
            ("add_conflict_free", N + conflict_w),
        ]
        for cname, idx in corruptions:
            assert abs(base_ass[idx]) == idx + 1
            bad_ass = list(base_ass)
            bad_ass[idx] = -bad_ass[idx]
            valb, confb = prep_shared.propagate(bad_ass)
            if not confb:
                # shared CNF forced X; both selector profiles must mismatch -> at-least-one conflict
                assert forced_selector_mismatch(valb, X, x_dummy) is not None, cname
                assert forced_selector_mismatch(valb, X, x_plant) is not None, cname
                mechanism = "selectors forced false -> at-least-one UP conflict"
            else:
                mechanism = "shared-CNF UP conflict"
            print(f"  corruption {cname} (idx={idx}): {mechanism} [OK]")
        print("Negative controls: 4/4 corrupted base assignments refuted [OK]")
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

    print(f"\nALL C3(3^2,1^5) CHECKS PASSED in {time.time()-t0:.2f}s")


if __name__ == "__main__":
    main()
