#!/usr/bin/env python3
"""
Standalone stdlib-only replay for the C_2(2^4,1^3)-invariant (cycle type 2^4 1^3)
M(11,7) = 1769 elimination.

Everything is rebuilt from raw multisets W_7 / W_6 / W_5 (ZERO pickles, ZERO
third-party imports, ZERO worker files):
  (a) all 18 global rows/caps derived inline; all 4,398 size-1,769 profiles via
      exact rational Gauss-Jordan;
  (b) C_2(2^4,1^3) orbits: 280 fixed words, 8,912 admissible free 2-orbits,
      672 self-colliding free orbits, 168 fixed / 3,920 free shadow orbits;
  (c) independent pure-Python soundness audit of fixedpair_relax: 11 disjoint
      roles, 7 exact INEQS shadow-class capacities, 110 ordered-pair identities,
      389,780 local integer states with nonnegative slacks, outside-pair
      evenness, fixed-pair role checks, and exhaustive CNF gadget checks;
  (d) independent pure-Python matching classifier (35 conflict components,
      component option signatures, exact aggregated DP search) reproduces the
      exact partition 2,392 fixed-infeasible + 2,006 fixed-feasible = 4,398;
  (e) byte-for-byte rebuilds of fixed_infeas_2392.cnf and grouped_all2006.cnf
      with exact SHA-256 assertions;
  (f) decompression and pure-RUP verification of BOTH shipped .drat.xz proofs
      with freshly compiled mini_drat (rat == 0; optional drat-trim -U);
  (g) dense planted sigma-invariant positive control (1,384 words, 5,990
      disjoint shadows) satisfying 100% of both shipped CNFs' shared clauses,
      plus 8 corrupted negative controls each hitting an immediate UP conflict.
"""
import argparse
import collections
import hashlib
import itertools
import lzma
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))

EXPECTED_FIX_CNF_SHA = "724353b386f3d0e7989a6f9d017fee5d3d27bd973ce778223809e1c1ab568d38"
EXPECTED_FIX_CNF_BYTES = 2284415
EXPECTED_FIX_CNF_VARS = 16998
EXPECTED_FIX_CNF_CLAUSES = 148927
EXPECTED_GROUP_CNF_SHA = "d6c1a51bf50eeb3740524dda9dcea4c924ec94c8a497a48f12caef006cf3128e"
EXPECTED_GROUP_CNF_BYTES = 4005623
EXPECTED_GROUP_CNF_VARS = 24670
EXPECTED_GROUP_CNF_CLAUSES = 254542
EXPECTED_KIS_XZ_SHA = "c8f2629c7a2eac094256a2904b37b1399ddd8aaf099da40cab435b5b331c5452"
EXPECTED_KIS_XZ_BYTES = 134280
EXPECTED_KIS_DRAT_SHA = "acbeb8a8502a15cbdd41f69b43dc07d539f3b07e42b2baa7b9567d69a814b655"
EXPECTED_KIS_DRAT_BYTES = 1566385
EXPECTED_GROUP_XZ_SHA = "54266577ff371bdba587b2f09752c38b74f07c4df98eb77acdd3a13a124626e6"
EXPECTED_GROUP_XZ_BYTES = 2376564
EXPECTED_GROUP_DRAT_SHA = "91c9eefdbf36f90eaf416306af9e593db0f8ab456eef3f4cb6af85ebaa6daf48"
EXPECTED_GROUP_DRAT_BYTES = 33777080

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

ROLES = [
    ((4, 1, 1, 1), 4, 1),    # 0: a
    ((3, 2, 1, 1), 3, 2),    # 1: c
    ((3, 2, 1, 1), 3, 1),    # 2: e
    ((3, 1, 1, 1, 1), 3, 1), # 3: g
    ((3, 3, 1), 3, 3),       # 4: H
    ((5, 1, 1), 5, 1),       # 5: B
    ((4, 2, 1), 4, 2),       # 6: F
    ((3, 2, 2), 3, 2),       # 7: I
    ((5, 2), 5, 2),          # 8: C
    ((4, 3), 4, 3),          # 9: D
    ((4, 2, 1), 4, 1),       # 10: Pv
]
INEQS = [
    ([2, 0, 0, 0, 0, 1, 1, 0, 0, 0, 1], 9),
    ([0, 2, 0, 0, 1, 0, 1, 1, 0, 0, 0], 9),
    ([0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1], 9),
    ([1, 1, 1, 3, 0, 0, 0, 0, 0, 0, 0], 36),
    ([0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0], 1),
    ([0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 0], 1),
    ([0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0], 1),
]
SLVEC_EXPR = [
    ([1, 2, 1, 2, 1, 1, 1, 1, 1, 0, 0], 35),
    ([1, 2, 1, 2, 1, 1, 2, 1, 2, 1, 0], 36),
    ([1, 2, 1, 2, 1, 2, 1, 1, 2, 0, 0], 36),
    ([1, 3, 1, 2, 2, 1, 2, 1, 1, 1, 0], 40),
    ([1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 25),
]
ROLES_BY_P = [[] for _ in range(15)]
for _r, (_pt, _pp, _qq) in enumerate(ROLES):
    ROLES_BY_P[P7I[_pt]].append(_r)
LOCMAX = [4, 4, 9, 12, 1, 1, 1, 9, 1, 1, 9]
PAIRS = [(8, 9), (9, 8), (8, 10), (10, 8), (9, 10), (10, 9)]
G = [1, 0, 3, 2, 5, 4, 7, 6, 8, 9, 10]


def sha256_bytes(b):
    return hashlib.sha256(b).hexdigest()


def sha256_file(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def ptype(w):
    return tuple(sorted((v for v in w if v > 0), reverse=True))


def gen_multisets(degree, k=11):
    out = []

    def rec(idx, rem, cur):
        if idx == k - 1:
            out.append(tuple(cur + [rem]))
            return
        for v in range(rem + 1):
            cur.append(v)
            rec(idx + 1, rem - v, cur)
            cur.pop()

    rec(0, degree, [])
    return out


def shadows(w):
    out = []
    for i, v in enumerate(w):
        if v > 0:
            z = list(w)
            z[i] -= 1
            out.append(tuple(z))
    return out


def act_sigma(w):
    out = [0] * 11
    for i, v in enumerate(w):
        out[G[i]] = v
    return tuple(out)


def orbit_sigma(w):
    u = act_sigma(w)
    return (w,) if u == w else (w, u)


def matches_role(w, i, j, r):
    pt, pp, qq = ROLES[r]
    return ptype(w) == pt and w[i] == pp and w[j] == qq


# ============================================================================
# Circuit & gadget encoders (same specification as fixedpair relaxation)
# ============================================================================
class RefCircuit:
    def __init__(self, top=0):
        self.nv = top
        self.clauses = []

    def newvar(self):
        self.nv += 1
        return self.nv

    def add_clause(self, *cl):
        self.clauses.append(list(cl))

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


def parity(C, lits):
    if not lits:
        return None
    cur = lits[0]
    for a in lits[1:]:
        cur = C.xor(cur, a)
    return cur


def build_seq_counter(C, lits, K):
    n = len(lits)
    assert 0 <= K <= n
    if K == 0:
        for x in lits:
            C.add_clause(-x)
        return []
    rows = [None] * (n + 1)
    for i in range(1, n + 1):
        x = lits[i - 1]
        prev = rows[i - 1]
        m = min(K, i)
        row = []
        for j in range(1, m + 1):
            z = C.newvar()
            ps = prev[j - 1] if prev is not None and j <= len(prev) else None
            pp = True if j == 1 else (prev[j - 2] if prev is not None and (j - 1) <= len(prev) else None)
            if ps is not None:
                C.add_clause(-ps, z)
            if pp is True:
                C.add_clause(-x, z)
            elif pp is not None:
                C.add_clause(-x, -pp, z)
            cl = [-z]
            if ps is not None:
                cl.append(ps)
            cl.append(x)
            C.add_clause(*cl)
            if pp is not True:
                cl = [-z]
                if ps is not None:
                    cl.append(ps)
                if pp is not None:
                    cl.append(pp)
                C.add_clause(*cl)
            row.append(z)
        rows[i] = row
        if i > 1 and K <= len(rows[i - 1]):
            C.add_clause(-x, -rows[i - 1][K - 1])
    return rows[n]


def cmp_const(C, bits, K, ge=True):
    if ge and K <= 0:
        return
    if (not ge) and K < 0:
        C.add_clause()
        return
    m = max(len(bits), K.bit_length())
    eq = True
    for i in range(m - 1, -1, -1):
        b = bits[i] if i < len(bits) else False
        if b is None:
            b = False
        kb = (K >> i) & 1
        if ge and kb == 1:
            if b is False:
                if eq is True:
                    C.add_clause()
                elif eq is not False:
                    C.add_clause(-eq)
            elif b is not True:
                if eq is True:
                    C.add_clause(b)
                elif eq is not False:
                    C.add_clause(-eq, b)
        if (not ge) and kb == 0:
            if b is True:
                if eq is True:
                    C.add_clause()
                elif eq is not False:
                    C.add_clause(-eq)
            elif b is not False:
                if eq is True:
                    C.add_clause(-b)
                elif eq is not False:
                    C.add_clause(-eq, -b)
        if i == 0:
            break
        if eq is False:
            continue
        if b is False:
            if kb == 1:
                eq = False
        elif b is True:
            if kb == 0:
                eq = False
        else:
            lit = b if kb == 1 else -b
            if eq is True:
                eq = lit
            else:
                new = C.newvar()
                C.add_clause(-new, eq)
                C.add_clause(-new, lit)
                C.add_clause(-eq, -lit, new)
                eq = new


def enforce_ge_bits(C, A, B):
    assert len(A) >= len(B), f"len(A)={len(A)} < len(B)={len(B)}"
    m = max(len(A), len(B))
    eq = True
    for i in range(m - 1, -1, -1):
        a = A[i] if i < len(A) else False
        b = B[i] if i < len(B) else False
        if a is None:
            a = False
        if b is None:
            b = False
        if b is True:
            if a is False:
                if eq is True:
                    C.add_clause()
                elif eq is not False:
                    C.add_clause(-eq)
            elif a is not True:
                if eq is True:
                    C.add_clause(a)
                elif eq is not False:
                    C.add_clause(-eq, a)
        elif b is False:
            pass
        else:
            assert isinstance(a, int) and not isinstance(a, bool)
            if eq is True:
                C.add_clause(-b, a)
            elif eq is not False:
                C.add_clause(-eq, -b, a)
        if i == 0:
            break
        if eq is False:
            continue
        if a is False and b is False:
            pass
        elif a is False:
            if b is True:
                eq = False
        elif a is True:
            if b is False:
                eq = False
        elif b is False:
            if eq is True:
                eq = -a
            else:
                new = C.newvar()
                C.add_clause(-new, eq)
                C.add_clause(-new, -a)
                C.add_clause(-eq, a, new)
                eq = new
        elif b is True:
            if eq is True:
                eq = a
            else:
                new = C.newvar()
                C.add_clause(-new, eq)
                C.add_clause(-new, a)
                C.add_clause(-eq, -a, new)
                eq = new
        else:
            x = C.xor(a, b)
            if eq is True:
                eq = -x
            else:
                new = C.newvar()
                C.add_clause(-new, eq)
                C.add_clause(-new, -x)
                C.add_clause(-eq, x, new)
                eq = new


def get_zero(C):
    if not hasattr(C, "_zero"):
        z = C.newvar()
        C.add_clause(-z)
        C._zero = z
    return C._zero


def scale_bits(C, bits, co):
    if co == 0 or not bits:
        return []
    z = get_zero(C)
    res = []
    k = 0
    c = co
    while c:
        if c & 1:
            sh = [z] * k + list(bits)
            res = C.add_bits(res, sh) if res else sh
        c >>= 1
        k += 1
    return res


def add_weighted_sum_bits(C, terms):
    acc = []
    for bits, co in terms:
        if co == 0 or not bits:
            continue
        sb = scale_bits(C, bits, co)
        if not sb:
            continue
        acc = C.add_bits(acc, sb) if acc else sb
    return acc


def _and(C, a, b):
    if a is False or b is False:
        return False
    if a is True:
        return b
    if b is True:
        return a
    return C.and_(a, b)


def _or(C, a, b):
    if a is True or b is True:
        return True
    if a is False:
        return b
    if b is False:
        return a
    return C.or_(a, b)


def _not(a):
    return (not a) if isinstance(a, bool) else -a


def ge_lit(C, bits, K):
    if K <= 0:
        return True
    if not bits:
        return False
    bits = [False if b is None else b for b in bits]
    m = max(len(bits), K.bit_length(), 1)
    eq = True
    res = False
    for i in range(m - 1, -1, -1):
        a = bits[i] if i < len(bits) else False
        kb = (K >> i) & 1
        if kb == 0:
            if a is True:
                res = _or(C, res, eq)
                eq = False
                break
            elif a is not False:
                win = _and(C, eq, a)
                res = _or(C, res, win)
                eq = _and(C, eq, -a)
                if eq is False:
                    break
        else:
            if a is False:
                eq = False
                break
            elif a is not True:
                eq = _and(C, eq, a)
                if eq is False:
                    break
    if eq is not False:
        res = _or(C, res, eq)
    return res


# ============================================================================
# Small pure-Python DPLL (for exhaustive gadget audit)
# ============================================================================
def small_sat(clauses, assumptions=()):
    nv = 0
    for cl in clauses:
        for l in cl:
            v = abs(l)
            if v > nv:
                nv = v
    for l in assumptions:
        if abs(l) > nv:
            nv = abs(l)
    val = [0] * (nv + 1)
    trail = []

    def assign(l):
        v = abs(l)
        s = 1 if l > 0 else -1
        if val[v] != 0:
            return val[v] == s
        val[v] = s
        trail.append(v)
        return True

    for l in assumptions:
        if not assign(l):
            return False

    def propagate():
        while True:
            changed = False
            for cl in clauses:
                free = 0
                freelit = 0
                sat = False
                for l in cl:
                    s = val[abs(l)]
                    if s == 0:
                        free += 1
                        freelit = l
                        if free > 1:
                            break
                    elif (l > 0 and s == 1) or (l < 0 and s == -1):
                        sat = True
                        break
                if sat:
                    continue
                if free == 0:
                    return False
                if free == 1:
                    if not assign(freelit):
                        return False
                    changed = True
            if not changed:
                return True

    def undo(mark):
        while len(trail) > mark:
            val[trail.pop()] = 0

    def rec():
        if not propagate():
            return False
        for v in range(1, nv + 1):
            if val[v] == 0:
                mark = len(trail)
                if assign(v) and rec():
                    return True
                undo(mark)
                mark = len(trail)
                if assign(-v) and rec():
                    return True
                undo(mark)
                return False
        return True

    ok = rec()
    return ok


# ============================================================================
# Pure-Python unit propagation engine (for shipped-CNF controls)
# ============================================================================
class UPEngine:
    def __init__(self, clauses, nv):
        self.clauses = clauses
        self.nv = nv
        occ = [[] for _ in range(2 * nv + 2)]
        for ci, cl in enumerate(clauses):
            for l in cl:
                idx = l if l > 0 else nv + (-l)
                if idx >= len(occ):
                    occ.extend([[] for _ in range(idx - len(occ) + 1)])
                occ[idx].append(ci)
        self.occ = occ

    def propagate(self, assumptions):
        nv = self.nv
        val = [0] * (nv + 1)
        trail = []
        occ = self.occ

        def get_occ(lit):
            idx = lit if lit > 0 else nv + (-lit)
            return occ[idx] if 0 <= idx < len(occ) else ()

        def assign(l):
            v = abs(l)
            s = 1 if l > 0 else -1
            if v > nv:
                return True
            if val[v] != 0:
                return val[v] == s
            val[v] = s
            trail.append(l)
            return True

        for l in assumptions:
            if not assign(l):
                return val, True
        qi = 0
        while qi < len(trail):
            L = trail[qi]
            qi += 1
            for ci in get_occ(-L):
                cl = self.clauses[ci]
                sat = False
                free = None
                nfree = 0
                for x in cl:
                    s = val[abs(x)]
                    if s == 0:
                        nfree += 1
                        if nfree > 1:
                            break
                        free = x
                    elif (x > 0 and s == 1) or (x < 0 and s == -1):
                        sat = True
                        break
                if sat:
                    continue
                if nfree == 0:
                    return val, True
                if nfree == 1:
                    if not assign(free):
                        return val, True
        return val, False


def clause_satisfied(cl, val):
    for l in cl:
        s = val[abs(l)]
        if (l > 0 and s == 1) or (l < 0 and s == -1):
            return True
    return False


def parse_dimacs(path):
    nv = nc = None
    clauses = []
    with open(path) as f:
        for line in f:
            line = line.strip()
            if not line or line.startswith("c"):
                continue
            if line.startswith("p cnf"):
                parts = line.split()
                nv, nc = int(parts[2]), int(parts[3])
                continue
            lits = [int(t) for t in line.split()]
            assert lits[-1] == 0
            clauses.append(lits[:-1])
    assert len(clauses) == nc
    return nv, clauses


# ============================================================================
# Sections
# ============================================================================
def build_raw_and_profiles():
    t0 = time.time()
    W7 = gen_multisets(7, 11)
    W6 = gen_multisets(6, 11)
    W5 = gen_multisets(5, 11)
    assert (len(W7), len(W6), len(W5)) == (19448, 8008, 3003)
    assert len(set(W7)) == 19448 and len(set(W6)) == 8008 and len(set(W5)) == 3003
    print(f"[OK] raw multisets |W7|={len(W7)}, |W6|={len(W6)}, |W5|={len(W5)}")

    by_p7 = [0] * 15
    hits6 = [[0] * 15 for _ in range(11)]
    for w in W7:
        p = P7I[ptype(w)]
        by_p7[p] += 1
        sh = shadows(w)
        assert len(sh) == len(set(sh))
        for z in sh:
            hits6[P6I[ptype(z)]][p] += 1

    ROWS = []
    CAPS = []
    for q in range(11):
        row = []
        for p in range(15):
            assert hits6[q][p] % by_p7[p] == 0
            row.append(hits6[q][p] // by_p7[p])
        ROWS.append(row)
        CAPS.append(sum(1 for z in W6 if P6I[ptype(z)] == q))
    assert sum(CAPS) == 8008

    for resid, outside_only, mcap in [((4, 1), False, 5), ((3, 2), False, 5),
                                      ((3, 2), True, 4), ((2, 2, 1), False, 5)]:
        cnt_p = [0] * 15
        for w in W7:
            p = P7I[ptype(w)]
            nz = [i for i, v in enumerate(w) if v > 0]
            for i, j in itertools.combinations(nz, 2):
                if outside_only and not (w[i] == 1 and w[j] == 1):
                    continue
                z = list(w)
                z[i] -= 1
                z[j] -= 1
                if ptype(z) == resid:
                    cnt_p[p] += 1
        row = []
        for p in range(15):
            assert cnt_p[p] % by_p7[p] == 0
            row.append(cnt_p[p] // by_p7[p])
        ROWS.append(row)
        CAPS.append(sum(1 for u in W5 if ptype(u) == resid) * mcap)

    s_cap_3111 = sum(1 for z in W6 if ptype(z) == (3, 1, 1, 1) and z[0] == 3)
    assert s_cap_3111 == 120
    for K in range(31):
        for GJ in range(121):
            if GJ + 4 * K <= 120 and 3 * GJ + 8 * K <= 290:
                assert GJ + 3 * K <= 102
    ROWS.append([0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 3, 0, 0, 0, 0])
    CAPS.append(1122)
    assert len(ROWS) == 16

    print("=== SOUNDNESS AUDIT OF fixedpair_relax ===")
    # all 11 roles pairwise disjoint on fixed pair (8,9) explicitly
    i0, j0 = 8, 9
    for w in W7:
        matched = [r for r in ROLES_BY_P[P7I[ptype(w)]] if w[i0] == ROLES[r][1] and w[j0] == ROLES[r][2]]
        assert len(matched) <= 1, f"word {w} matches multiple roles"

    w6_class_cap = collections.Counter()
    for z in W6:
        w6_class_cap[(P6I[ptype(z)], z[i0], z[j0])] += 1
    role_sh_vec = []
    for r in range(11):
        ws = [w for w in W7 if matches_role(w, i0, j0, r)]
        assert len(ws) > 0
        seen_vecs = set()
        for w in ws:
            cnt = collections.Counter()
            for z in shadows(w):
                cnt[(P6I[ptype(z)], z[i0], z[j0])] += 1
            seen_vecs.add(tuple(sorted(cnt.items())))
        assert len(seen_vecs) == 1, f"non-uniform role {r}"
        role_sh_vec.append(dict(seen_vecs.pop()))
    for idx_iq, (coeffs, cap) in enumerate(INEQS):
        matching = []
        for cl, total_cap in w6_class_cap.items():
            vec = [role_sh_vec[r].get(cl, 0) for r in range(11)]
            if vec == coeffs and total_cap == cap:
                matching.append(cl)
        assert len(matching) >= 1, f"INEQ {idx_iq} matches no W6 shadow class"
    derived_max = []
    for r in range(11):
        ub = min(cap // coeffs[r] for coeffs, cap in INEQS if coeffs[r] > 0)
        derived_max.append(ub)
    assert derived_max == LOCMAX
    print(f"[OK] 11 roles pairwise disjoint; 7 INEQS == exact W6 shadow-class capacities; LOCMAX={LOCMAX}")

    # Exhaustive local state enumeration
    num_states = 0
    max_slack = [0] * 5
    min_slack = [10 ** 9] * 5
    max_expr = [0] * 5

    def enum_ineqs(r, cur):
        nonlocal num_states
        if r == 11:
            num_states += 1
            for kk, (coeffs, const) in enumerate(SLVEC_EXPR):
                val = sum(coeffs[t] * cur[t] for t in range(11))
                sl = const - val
                if val > max_expr[kk]:
                    max_expr[kk] = val
                if sl > max_slack[kk]:
                    max_slack[kk] = sl
                if sl < min_slack[kk]:
                    min_slack[kk] = sl
            return
        for v in range(derived_max[r] + 1):
            cur.append(v)
            ok = True
            for coeffs, cap in INEQS:
                if coeffs[r] > 0:
                    if sum(coeffs[t] * cur[t] for t in range(r + 1)) > cap:
                        ok = False
                        break
            if ok:
                enum_ineqs(r + 1, cur)
            cur.pop()

    enum_ineqs(0, [])
    assert num_states == 389780, num_states
    assert all(s >= 0 for s in min_slack)
    assert max_slack == [35, 36, 36, 40, 25], max_slack
    print(f"[OK] exhaustive INEQS state enumeration: {num_states} states, slacks >= 0, max slacks {max_slack}")

    # 110 ordered pairs identities
    pairs110 = [(i, j) for i in range(11) for j in range(11) if i != j]
    assert len(pairs110) == 110
    R_from_p = [[0] * 15 for _ in range(11)]
    E_from_p = [[0] * 15 for _ in range(5)]
    seen_role_by_p = [set() for _ in range(15)]
    seen_expr_by_p = [set() for _ in range(15)]
    w_info = []
    for w in W7:
        p = P7I[ptype(w)]
        w_info.append((w, p, ROLES_BY_P[p]))
    for w, p, rp in w_info:
        rtot = [0] * 11
        if rp:
            for i, j in pairs110:
                wi = w[i]
                wj = w[j]
                for r in rp:
                    _, pp, qq = ROLES[r]
                    if wi == pp and wj == qq:
                        rtot[r] += 1
        etot = [sum(coeffs[r] * rtot[r] for r in range(11)) for coeffs, _ in SLVEC_EXPR]
        seen_role_by_p[p].add(tuple(rtot))
        seen_expr_by_p[p].add(tuple(etot))
    for p in range(15):
        assert len(seen_role_by_p[p]) == 1, p
        assert len(seen_expr_by_p[p]) == 1, p
        rtot = next(iter(seen_role_by_p[p]))
        etot = next(iter(seen_expr_by_p[p]))
        for r in range(11):
            R_from_p[r][p] = rtot[r]
        for kk in range(5):
            E_from_p[kk][p] = etot[kk]
    expected_R = [
        (6, 3), (9, 1), (9, 2), (10, 4), (7, 2), (3, 2),
        (5, 1), (8, 2), (2, 1), (4, 1), (5, 1),
    ]
    for r, (ep, ec) in enumerate(expected_R):
        want = [ec if p == ep else 0 for p in range(15)]
        assert R_from_p[r] == want, f"R[{r}] mismatch"
    expected_E = [
        [0, 0, 1, 2, 0, 1, 3, 2, 2, 4, 8, 0, 0, 0, 0],
        [0, 0, 2, 2, 1, 2, 3, 2, 2, 4, 8, 0, 0, 0, 0],
        [0, 0, 2, 4, 0, 1, 3, 2, 2, 4, 8, 0, 0, 0, 0],
        [0, 0, 1, 2, 1, 2, 3, 4, 2, 5, 8, 0, 0, 0, 0],
        [0, 0, 1, 2, 1, 2, 3, 2, 2, 3, 4, 0, 0, 0, 0],
    ]
    for kk in range(5):
        assert E_from_p[kk] == expected_E[kk], f"E[{kk}] mismatch"
    ROWS.append(E_from_p[3])
    CAPS.append(110 * 40)
    ROWS.append(E_from_p[4])
    CAPS.append(110 * 25)
    assert len(ROWS) == 18 and CAPS[16] == 4400 and CAPS[17] == 2750
    print("[OK] all 110 ordered-pair identities R[0..10] and Q,C0,C1,ROWS[16..17] verified on all 19,448 words")

    # Profiles via exact rational Gauss-Jordan
    W_VEC = [1680, 300, 840, 0, 634, 94, 0, 576, 116, 288, 240, 334, 0, 0, 252, 60, 97, 109]
    for p in range(15):
        lhs = sum(W_VEC[j] * ROWS[j][p] for j in range(18))
        assert lhs == 1680 + (300 if p == 1 else 0)
    cap_wt = sum(W_VEC[j] * CAPS[j] for j in range(18))
    assert cap_wt == 2973960
    budget = cap_wt - 1680 * 1769
    assert budget == 2040
    pos_rows = [j for j in range(18) if W_VEC[j] > 0]
    assert len(pos_rows) == 14
    M_mat = [[Fraction(ROWS[j][p]) for p in range(15)] for j in pos_rows]
    M_mat.append([Fraction(1 if p == 1 else 0) for p in range(15)])

    def invert_mat(A):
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
        return [row[n:] for row in aug]

    Minv = invert_mat(M_mat)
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
    print(f"[OK] exact rational Gauss-Jordan: {len(sl_allocs)} slack allocations -> {len(profs)} profiles in {time.time()-t0:.2f}s")
    return W7, W6, W5, ROWS, CAPS, profs, w_info


def gadget_audit():
    t0 = time.time()
    # add_many with duplicate literals (weights 3,2,1)
    C = RefCircuit(0)
    x1, x2, x3 = C.newvar(), C.newvar(), C.newvar()
    occ = [x1, x1, x1, x2, x2, x3]
    bits = C.add_many(occ)
    for a1, a2, a3 in itertools.product([0, 1], repeat=3):
        tot = 3 * a1 + 2 * a2 + a3
        ass = [x1 if a1 else -x1, x2 if a2 else -x2, x3 if a3 else -x3]
        out_ass = [bits[i] if (tot >> i) & 1 else -bits[i] for i in range(len(bits))]
        assert small_sat(C.clauses, ass + out_ass)
        for flip in range(len(bits)):
            bad = list(out_ass)
            bad[flip] = -bad[flip]
            assert not small_sat(C.clauses, ass + bad)
    # sequential counter K=0..6 with duplicate literals
    for K in range(0, 7):
        C = RefCircuit(0)
        x1, x2, x3 = C.newvar(), C.newvar(), C.newvar()
        occ = [x1, x1, x1, x2, x2, x3]
        S = build_seq_counter(C, occ, K)
        for a1, a2, a3 in itertools.product([0, 1], repeat=3):
            tot = 3 * a1 + 2 * a2 + a3
            ass = [x1 if a1 else -x1, x2 if a2 else -x2, x3 if a3 else -x3]
            if tot > K:
                assert not small_sat(C.clauses, ass)
            else:
                s_ass = [S[j] if tot >= j + 1 else -S[j] for j in range(K)]
                assert small_sat(C.clauses, ass + s_ass)
                for flip in range(K):
                    bad = list(s_ass)
                    bad[flip] = -bad[flip]
                    assert not small_sat(C.clauses, ass + bad)
    # enforce_ge_bits all widths 1 <= wB <= wA <= 4
    for wA in range(1, 5):
        for wB in range(1, wA + 1):
            C = RefCircuit(0)
            A = [C.newvar() for _ in range(wA)]
            B = [C.newvar() for _ in range(wB)]
            enforce_ge_bits(C, A, B)
            for a in range(1 << wA):
                for b in range(1 << wB):
                    ass = [A[i] if (a >> i) & 1 else -A[i] for i in range(wA)] + \
                          [B[i] if (b >> i) & 1 else -B[i] for i in range(wB)]
                    assert small_sat(C.clauses, ass) == (a >= b), (wA, wB, a, b)
    # multi-bit weighted sum 3*A + 2*B + D
    C = RefCircuit(0)
    A = [C.newvar() for _ in range(3)]
    B = [C.newvar() for _ in range(2)]
    D_ = [C.newvar() for _ in range(2)]
    out = add_weighted_sum_bits(C, [(A, 3), (B, 2), (D_, 1)])
    for a in range(8):
        for b in range(4):
            for d in range(4):
                tot = 3 * a + 2 * b + d
                ass = [A[i] if (a >> i) & 1 else -A[i] for i in range(3)] + \
                      [B[i] if (b >> i) & 1 else -B[i] for i in range(2)] + \
                      [D_[i] if (d >> i) & 1 else -D_[i] for i in range(2)]
                out_ass = [out[i] if (tot >> i) & 1 else -out[i] for i in range(len(out))]
                assert tot < (1 << len(out))
                assert small_sat(C.clauses, ass + out_ass)
                for flip in range(len(out)):
                    bad = list(out_ass)
                    bad[flip] = -bad[flip]
                    assert not small_sat(C.clauses, ass + bad)
    # cmp_const & ge_lit across widths 1..4 and K in [-2, 2^w + 2]
    for w in range(1, 5):
        for K in range(-2, (1 << w) + 3):
            for ge in (True, False):
                C = RefCircuit(0)
                bits = [C.newvar() for _ in range(w)]
                cmp_const(C, bits, K, ge=ge)
                for v in range(1 << w):
                    ass = [bits[i] if (v >> i) & 1 else -bits[i] for i in range(w)]
                    want = (v >= K) if ge else (v <= K)
                    assert small_sat(C.clauses, ass) == want
            C = RefCircuit(0)
            bits = [C.newvar() for _ in range(w)]
            g = ge_lit(C, bits, K)
            for v in range(1 << w):
                ass = [bits[i] if (v >> i) & 1 else -bits[i] for i in range(w)]
                want = (v >= K)
                if isinstance(g, bool):
                    assert g == want
                else:
                    assert small_sat(C.clauses, ass + [g]) == want
                    assert small_sat(C.clauses, ass + [-g]) == (not want)
    print(f"[OK] exhaustive gadget audit passed (add_many dup, seq_counter K=0..6, enforce_ge_bits, weighted sum, cmp_const/ge_lit) in {time.time()-t0:.2f}s")


def build_orbits_fixed(W7, W6, ROWS, CAPS):
    t0 = time.time()
    sh_orb_of = {}
    sh_orbits = []
    for z in W6:
        if z in sh_orb_of:
            continue
        o = orbit_sigma(z)
        oid = len(sh_orbits)
        sh_orbits.append(o)
        for u in o:
            sh_orb_of[u] = oid
    stype = [P6I[ptype(o[0])] for o in sh_orbits]
    Fcap = [sum(1 for i, o in enumerate(sh_orbits) if len(o) == 1 and stype[i] == q) for q in range(11)]
    Ffree = [sum(1 for i, o in enumerate(sh_orbits) if len(o) == 2 and stype[i] == q) for q in range(11)]
    assert sum(Fcap) == 168 and sum(Ffree) == 3920 and len(sh_orbits) == 4088
    assert all(CAPS[q] == Fcap[q] + 2 * Ffree[q] for q in range(11))

    seen = set()
    fixed_w = []
    free_adm = []
    free_col = []
    for w in W7:
        if w in seen:
            continue
        o = orbit_sigma(w)
        for u in o:
            seen.add(u)
        if len(o) == 1:
            fixed_w.append(o[0])
        else:
            s0 = set(shadows(o[0]))
            s1 = set(shadows(o[1]))
            if s0 & s1:
                free_col.append(o)
            else:
                cov = frozenset(sh_orb_of[z] for z in s0)
                assert all(len(sh_orbits[s]) == 2 for s in cov), "free orbit touches fixed shadow"
                free_adm.append({"o": o, "p": P7I[ptype(o[0])], "cov": cov})
    assert len(fixed_w) == 280 and len(free_adm) == 8912 and len(free_col) == 672
    assert 280 + 2 * 8912 + 2 * 672 == 19448
    print(f"[OK] orbits: 280 fixed words, 8912 admissible free 2-orbits, 672 colliding; "
          f"168 fixed / 3920 free shadow orbits; 0 free->fixed collisions")

    fixed_data = []
    for w in fixed_w:
        cov = frozenset(sh_orb_of[z] for z in shadows(w))
        fcv = [0] * 11
        for so in cov:
            if len(sh_orbits[so]) == 1:
                fcv[stype[so]] += 1
        fixed_data.append({"w": w, "p": P7I[ptype(w)], "cov": cov, "fcv": fcv})
    N = len(fixed_data)
    M = len(free_adm)
    A2 = [sum(1 for d in free_adm if d["p"] == p) for p in range(15)]
    FTYPE = [[u + 1 for u, d in enumerate(fixed_data) if d["p"] == p] for p in range(15)]

    # fixed-pair role checks & outside parity
    fixed_set = set(fixed_w)
    for pi, (i, j) in enumerate(PAIRS):
        for r in range(11):
            f_cnt = sum(1 for w in fixed_w if matches_role(w, i, j, r))
            a_cnt = sum(1 for o in free_adm if matches_role(o["o"][0], i, j, r))
            for o in free_adm:
                assert matches_role(o["o"][0], i, j, r) == matches_role(o["o"][1], i, j, r)
            u_role = f_cnt + 2 * a_cnt
            U = min(LOCMAX[r], u_role)
            if r in (4, 5, 6, 8, 9):
                assert f_cnt == 1 and a_cnt == 0 and u_role == 1 and U == 1, (pi, r, f_cnt, a_cnt)
            k_bits = U.bit_length()
            k_fbits = f_cnt.bit_length() if f_cnt > 0 else 0
            assert k_fbits <= k_bits, (pi, r, f_cnt, U)
    print("[OK] 6x11 fixed-pair roles: roles 4,5,6,8,9 have f_cnt=1,a_cnt=0; all enforce_ge_bits widths valid")

    outside = [(i, j) for (i, j) in [(a, b) for a in range(11) for b in range(11) if a != b]
               if (i, j) not in set(PAIRS)]
    assert len(outside) == 104
    out_orbits = set()
    for (i, j) in outside:
        img = (G[i], G[j])
        assert img != (i, j) and img in set(outside)
        out_orbits.add(tuple(sorted([(i, j), img])))
    assert len(out_orbits) == 52

    for w in fixed_w:
        p = P7I[ptype(w)]
        rp = ROLES_BY_P[p]
        if not rp:
            continue
        for r in rp:
            _, pp, qq = ROLES[r]
            s = 0
            for (i, j) in outside:
                if w[i] == pp and w[j] == qq:
                    s += 1
            assert s % 2 == 0, (w, r, s)
    for o in free_adm:
        p = P7I[ptype(o["o"][0])]
        rp = ROLES_BY_P[p]
        if not rp:
            continue
        for r in rp:
            _, pp, qq = ROLES[r]
            s = 0
            for w in o["o"]:
                for (i, j) in outside:
                    if w[i] == pp and w[j] == qq:
                        s += 1
            assert s % 2 == 0, (o, r, s)
    print("[OK] outside 104 pairs = 52 free sigma-orbits; role-match counts EVEN on all 280 fixed words and 8912 free orbits")
    return fixed_data, free_adm, sh_orbits, sh_orb_of, stype, Fcap, N, M, A2, FTYPE


def classify_fixed_profiles(profs, fixed_data, free_adm, sh_orbits, stype, Fcap, ROWS, CAPS, A2, FTYPE):
    """Independent pure-Python exact matching classifier over 35 conflict components."""
    t0 = time.time()
    N = len(fixed_data)
    # Conflict graph components (fixed words adjacent iff they share a shadow orbit)
    adj = [0] * N
    covs = [d["cov"] for d in fixed_data]
    for i in range(N):
        ci = covs[i]
        for j in range(i + 1, N):
            if ci & covs[j]:
                adj[i] |= 1 << j
                adj[j] |= 1 << i
    seen = 0
    comps = []
    for u in range(N):
        if (seen >> u) & 1:
            continue
        seen |= 1 << u
        stack = [u]
        comp = []
        while stack:
            v = stack.pop()
            comp.append(v)
            mm = adj[v] & ~seen
            while mm:
                lb = mm & -mm
                w = lb.bit_length() - 1
                mm ^= lb
                if not ((seen >> w) & 1):
                    seen |= 1 << w
                    stack.append(w)
        comps.append(comp)
    comps.sort(key=lambda c: (-len(c), min(c)))

    # Enumerate distinct option signatures per component
    comp_opts = []
    for comp in comps:
        k = len(comp)
        local_adj = [0] * k
        for a in range(k):
            for b in range(k):
                if a != b and ((adj[comp[a]] >> comp[b]) & 1):
                    local_adj[a] |= 1 << b
        Pt = sorted(set(fixed_data[w]["p"] for w in comp))
        shs = sorted(set(s for w in comp for s in fixed_data[w]["cov"] if len(sh_orbits[s]) == 1))
        Qt = sorted(set(stype[s] for s in shs))
        wp = [Pt.index(fixed_data[w]["p"]) for w in comp]
        wcov = [[fixed_data[w]["fcv"][q] for q in Qt] for w in comp]
        fcapc = [sum(1 for s in shs if stype[s] == q) for q in Qt]
        opts = set()
        pc = [0] * len(Pt)
        cc = [0] * len(Qt)

        def rec(rem):
            if rem == 0:
                opts.add((tuple(pc), tuple(fcapc[j] - cc[j] for j in range(len(Qt)))))
                return
            mm = rem
            v = -1
            bd = -1
            while mm:
                lb = mm & -mm
                u2 = lb.bit_length() - 1
                mm ^= lb
                d = (local_adj[u2] & rem).bit_count()
                if d > bd:
                    bd = d
                    v = u2
            rec(rem & ~(1 << v))
            pc[wp[v]] += 1
            wc = wcov[v]
            for j in range(len(Qt)):
                cc[j] += wc[j]
            rec(rem & ~(1 << v) & ~local_adj[v])
            pc[wp[v]] -= 1
            for j in range(len(Qt)):
                cc[j] -= wc[j]

        rec((1 << k) - 1)
        comp_opts.append((Pt, Qt, sorted(opts)))

    # Group components with identical option signature sets
    def full_sig(Pt, Qt, opt):
        f = tuple((p, opt[0][i]) for i, p in enumerate(Pt) if opt[0][i])
        dd = tuple((q, opt[1][i]) for i, q in enumerate(Qt) if opt[1][i])
        return (f, dd)

    group_map = {}
    for ci, (Pt, Qt, opts) in enumerate(comp_opts):
        key = tuple(sorted(full_sig(Pt, Qt, o) for o in opts))
        group_map.setdefault(key, []).append(ci)
    group_items = sorted(group_map.items(), key=lambda kv: (-len(kv[1]), kv[1][0]))

    # Global upper bounds on uncovered fixed shadows from profiles
    maxDglob = [0] * 11
    for x in profs:
        for q in range(11):
            slack = CAPS[q] - sum(ROWS[q][p] * x[p] for p in range(15))
            D = min(Fcap[q], slack)
            if D > maxDglob[q]:
                maxDglob[q] = D

    agg = []
    for key, idxs in group_items:
        first_ci = idxs[0]
        Pt_all, Qt_all, _ = comp_opts[first_ci]
        # dense option vectors over union dims for this group
        Pd = sorted(set(p for opt in key for p, _ in opt[0]))
        Qd = sorted(set(q for opt in key for q, _ in opt[1]))
        opt_vecs = []
        for (f, dd) in key:
            fv = {p: v for p, v in f}
            dv = {q: v for q, v in dd}
            if any(v > maxDglob[q] for q, v in dv.items()):
                continue
            opt_vecs.append((fv, dv))
        m = len(idxs)
        states = {(tuple([0] * len(Pd)), tuple([0] * len(Qd)))}
        for _step in range(m):
            nxt = set()
            for sp, sq in states:
                for fv, dv in opt_vecs:
                    np = tuple(sp[i] + fv.get(Pd[i], 0) for i in range(len(Pd)))
                    ok = True
                    for i, q in enumerate(Qd):
                        if sq[i] + dv.get(q, 0) > maxDglob[q]:
                            ok = False
                            break
                    if not ok:
                        continue
                    nq = tuple(sq[i] + dv.get(Qd[i], 0) for i in range(len(Qd)))
                    nxt.add((np, nq))
            states = nxt
        agg.append((Pd, Qd, sorted(states), m))
    ng = len(agg)

    occurP = {p: [] for p in range(15)}
    occurQ = {q: [] for q in range(11)}
    for gi, (Pd, Qd, states, m) in enumerate(agg):
        for p in Pd:
            occurP[p].append(gi)
        for q in Qd:
            occurQ[q].append(gi)
    exclP = [set(p for p in range(15) if occurP[p] == [gi]) for gi in range(ng)]
    exclQ = [set(q for q in range(11) if occurQ[q] == [gi]) for gi in range(ng)]

    gdata = []
    for gi, (Pd, Qd, states, m) in enumerate(agg):
        dP = {p: i for i, p in enumerate(Pd)}
        dQ = {q: i for i, q in enumerate(Qd)}
        masks = {}
        for p in Pd:
            i = dP[p]
            vals = [sp[i] for sp, sq in states]
            mx = max(vals) if vals else 0
            bucket = [0] * (mx + 1)
            for idx, v in enumerate(vals):
                bucket[v] |= 1 << idx
            cum = []
            acc = 0
            for v in range(mx + 1):
                acc |= bucket[v]
                cum.append(acc)
            par = [0, 0]
            for idx, v in enumerate(vals):
                par[v & 1] |= 1 << idx
            masks[("p", p)] = (cum, par)
        for q in Qd:
            i = dQ[q]
            vals = [sq[i] for sp, sq in states]
            mx = max(vals) if vals else 0
            bucket = [0] * (mx + 1)
            for idx, v in enumerate(vals):
                bucket[v] |= 1 << idx
            cum = []
            acc = 0
            for v in range(mx + 1):
                acc |= bucket[v]
                cum.append(acc)
            par = [0, 0]
            for idx, v in enumerate(vals):
                par[v & 1] |= 1 << idx
            masks[("q", q)] = (cum, par)
        allmask = (1 << len(states)) - 1
        gdata.append((Pd, Qd, states, dP, dQ, masks, allmask))

    def le(masks, key, v, allmask):
        cum, par = masks[key]
        if v < 0:
            return 0
        if v >= len(cum):
            return allmask
        return cum[v]

    order = sorted(range(ng), key=lambda gi: (-(len(exclP[gi]) + len(exclQ[gi])), gi))

    def bounds(x):
        minF = [0] * 15
        maxF = [0] * 15
        parF = [0] * 15
        for p in range(15):
            L = max(0, x[p] - 2 * A2[p])
            U = min(len(FTYPE[p]), x[p])
            par = x[p] & 1
            lo = L if (L & 1) == par else L + 1
            hi = U if (U & 1) == par else U - 1
            if lo > hi:
                return None
            minF[p] = lo
            maxF[p] = hi
            parF[p] = par
        minD = [0] * 11
        maxD = [0] * 11
        parD = [0] * 11
        for q in range(11):
            slack = CAPS[q] - sum(ROWS[q][p] * x[p] for p in range(15))
            D = min(Fcap[q], slack)
            par = slack & 1
            lo = par
            hi = D if (D & 1) == par else D - 1
            if hi < lo:
                return None
            minD[q] = lo
            maxD[q] = hi
            parD[q] = par
        return minF, maxF, parF, minD, maxD, parD

    feas_idx = []
    infeas_idx = []
    for prof_i, x in enumerate(profs):
        b = bounds(x)
        res = False
        if b is not None:
            minF, maxF, parF, minD, maxD, parD = b
            flists = []
            ok0 = True
            for gi in order:
                Pd, Qd, states, dP, dQ, masks, allmask = gdata[gi]
                mask = allmask
                for p in Pd:
                    mask &= le(masks, ("p", p), maxF[p], allmask)
                for q in Qd:
                    mask &= le(masks, ("q", q), maxD[q], allmask)
                for p in exclP[gi]:
                    mask &= le(masks, ("p", p), maxF[p], allmask) & \
                            ~le(masks, ("p", p), minF[p] - 1, allmask) & \
                            masks[("p", p)][1][parF[p]]
                for q in exclQ[gi]:
                    mask &= le(masks, ("q", q), maxD[q], allmask) & \
                            ~le(masks, ("q", q), minD[q] - 1, allmask) & \
                            masks[("q", q)][1][parD[q]]
                lst = []
                mm = mask
                while mm:
                    lb = mm & -mm
                    idx = lb.bit_length() - 1
                    mm ^= lb
                    sp, sq = states[idx]
                    lst.append((sp, sq))
                if not lst:
                    ok0 = False
                    break
                flists.append((gi, lst))
            if ok0:
                n = len(flists)
                sufmin = [[0] * 26 for _ in range(n + 1)]
                sufmax = [[0] * 26 for _ in range(n + 1)]
                sufpar = [[1] * 26 for _ in range(n + 1)]
                for pos in range(n - 1, -1, -1):
                    gi, lst = flists[pos]
                    Pd, Qd, states, dP, dQ, masks, allmask = gdata[gi]
                    smn = sufmin[pos + 1][:]
                    smx = sufmax[pos + 1][:]
                    spr = sufpar[pos + 1][:]
                    for p in Pd:
                        vals = [sp[dP[p]] for sp, sq in lst]
                        mn = min(vals)
                        mx = max(vals)
                        pv = 0
                        for v in vals:
                            pv |= 1 << (v & 1)
                        smn[p] += mn
                        smx[p] += mx
                        old = spr[p]
                        new = 0
                        if pv & 1:
                            if old & 1:
                                new |= 1
                            if old & 2:
                                new |= 2
                        if pv & 2:
                            if old & 1:
                                new |= 2
                            if old & 2:
                                new |= 1
                        spr[p] = new
                    for q in Qd:
                        vals = [sq[dQ[q]] for sp, sq in lst]
                        mn = min(vals)
                        mx = max(vals)
                        pv = 0
                        for v in vals:
                            pv |= 1 << (v & 1)
                        smn[15 + q] += mn
                        smx[15 + q] += mx
                        old = spr[15 + q]
                        new = 0
                        if pv & 1:
                            if old & 1:
                                new |= 1
                            if old & 2:
                                new |= 2
                        if pv & 2:
                            if old & 1:
                                new |= 2
                            if old & 2:
                                new |= 1
                        spr[15 + q] = new
                    sufmin[pos] = smn
                    sufmax[pos] = smx
                    sufpar[pos] = spr
                feasible = True
                for p in range(15):
                    if sufmax[0][p] < minF[p] or sufmin[0][p] > maxF[p]:
                        feasible = False
                        break
                    if not (sufpar[0][p] & (1 << parF[p])):
                        feasible = False
                        break
                if feasible:
                    for q in range(11):
                        if sufmax[0][15 + q] < minD[q] or sufmin[0][15 + q] > maxD[q]:
                            feasible = False
                            break
                        if not (sufpar[0][15 + q] & (1 << parD[q])):
                            feasible = False
                            break
                if feasible:
                    cur = [0] * 26

                    def dfs(pos):
                        if pos == n:
                            for p in range(15):
                                if not (minF[p] <= cur[p] <= maxF[p] and (cur[p] & 1) == parF[p]):
                                    return False
                            for q in range(11):
                                if not (minD[q] <= cur[15 + q] <= maxD[q] and (cur[15 + q] & 1) == parD[q]):
                                    return False
                            return True
                        smn = sufmin[pos]
                        smx = sufmax[pos]
                        spr = sufpar[pos]
                        for p in range(15):
                            if cur[p] + smx[p] < minF[p] or cur[p] + smn[p] > maxF[p]:
                                return False
                            if not (spr[p] & (1 << (parF[p] ^ (cur[p] & 1)))):
                                return False
                        for q in range(11):
                            c = cur[15 + q]
                            if c + smx[15 + q] < minD[q] or c + smn[15 + q] > maxD[q]:
                                return False
                            if not (spr[15 + q] & (1 << (parD[q] ^ (c & 1)))):
                                return False
                        gi, lst = flists[pos]
                        Pd, Qd, states, dP, dQ, masks, allmask = gdata[gi]
                        for sp, sq in lst:
                            ok2 = True
                            for i, p in enumerate(Pd):
                                if cur[p] + sp[i] > maxF[p]:
                                    ok2 = False
                                    break
                            if not ok2:
                                continue
                            for i, q in enumerate(Qd):
                                if cur[15 + q] + sq[i] > maxD[q]:
                                    ok2 = False
                                    break
                            if not ok2:
                                continue
                            for i, p in enumerate(Pd):
                                cur[p] += sp[i]
                            for i, q in enumerate(Qd):
                                cur[15 + q] += sq[i]
                            if dfs(pos + 1):
                                return True
                            for i, p in enumerate(Pd):
                                cur[p] -= sp[i]
                            for i, q in enumerate(Qd):
                                cur[15 + q] -= sq[i]
                        return False

                    res = dfs(0)
        if res:
            feas_idx.append(prof_i)
        else:
            infeas_idx.append(prof_i)
    assert len(infeas_idx) == 2392 and len(feas_idx) == 2006, (len(infeas_idx), len(feas_idx))
    assert infeas_idx + feas_idx and set(infeas_idx) | set(feas_idx) == set(range(4398))
    assert not (set(infeas_idx) & set(feas_idx))
    print(f"[OK] independent matching classifier: {len(infeas_idx)} fixed-infeasible + {len(feas_idx)} fixed-feasible = 4398 (exact partition, zero gaps) in {time.time()-t0:.2f}s")
    return infeas_idx, feas_idx, comps, comp_opts


def rebuild_cnfs(profs, fixed_data, free_adm, sh_orbits, stype, Fcap, ROWS, CAPS, N, A2, FTYPE,
                 infeas_idx, feas_idx, tmpdir):
    t0 = time.time()
    # ---- fixed_infeas_2392.cnf ----
    allcov = sorted(set().union(*(d["cov"] for d in fixed_data), *(d["cov"] for d in free_adm)))
    shmap = {s: i for i, s in enumerate(allcov)}
    byorb_f = [[] for _ in allcov]
    for u, d in enumerate(fixed_data):
        for s in d["cov"]:
            byorb_f[shmap[s]].append(u + 1)
    C_fix = RefCircuit(N)
    for lst in byorb_f:
        for a in range(len(lst)):
            for b in range(a + 1, len(lst)):
                C_fix.add_clause(-lst[a], -lst[b])
    S_type = []
    Par_type = []
    for p in range(15):
        S_type.append(build_seq_counter(C_fix, list(FTYPE[p]), len(FTYPE[p])))
        Par_type.append(parity(C_fix, list(FTYPE[p])))
    S_sh = []
    Par_sh = []
    SHOCC = []
    for q in range(11):
        occ = []
        odd = []
        for u, d in enumerate(fixed_data):
            w = d["fcv"][q]
            if w:
                occ.extend([u + 1] * w)
                if w & 1:
                    odd.append(u + 1)
        SHOCC.append(occ)
        S_sh.append(build_seq_counter(C_fix, occ, Fcap[q]))
        Par_sh.append(parity(C_fix, odd))

    def fixed_profile_ass(x):
        ass = []
        imp = False
        for p in range(15):
            n = len(FTYPE[p])
            U = min(n, x[p])
            L = max(0, x[p] - 2 * A2[p])
            tgt = x[p] & 1
            if L > U:
                imp = True
                continue
            S = S_type[p]
            if L > 0:
                ass.append(S[L - 1])
            if U < n:
                ass.append(-S[U])
            par = Par_type[p]
            if par is None:
                if tgt:
                    imp = True
            else:
                ass.append(par if tgt else -par)
        for q in range(11):
            slack = CAPS[q] - sum(ROWS[q][p] * x[p] for p in range(15))
            Fq = Fcap[q]
            L = max(0, Fq - slack)
            tgt = (Fq - slack) & 1
            if L > Fq:
                imp = True
                continue
            S = S_sh[q]
            if L > 0:
                ass.append(S[L - 1])
            par = Par_sh[q]
            if par is None:
                if tgt:
                    imp = True
            else:
                ass.append(par if tgt else -par)
        return ass, imp

    fix_clauses = list(C_fix.clauses)
    fix_nv = C_fix.nv
    fix_base_nv = C_fix.nv
    fix_base_ncl = len(C_fix.clauses)
    fix_sels = []
    for i in infeas_idx:
        fix_nv += 1
        s = fix_nv
        fix_sels.append(s)
        ass, imp = fixed_profile_ass(profs[i])
        if imp:
            fix_clauses.append([-s])
        else:
            for lit in ass:
                fix_clauses.append([-s, lit])
    fix_clauses.append(fix_sels)
    fix_bytes = (f"p cnf {fix_nv} {len(fix_clauses)}\n" +
                 "".join(" ".join(map(str, cl)) + " 0\n" for cl in fix_clauses)).encode()
    assert fix_nv == EXPECTED_FIX_CNF_VARS, fix_nv
    assert len(fix_clauses) == EXPECTED_FIX_CNF_CLAUSES, len(fix_clauses)
    assert len(fix_bytes) == EXPECTED_FIX_CNF_BYTES, len(fix_bytes)
    assert sha256_bytes(fix_bytes) == EXPECTED_FIX_CNF_SHA, sha256_bytes(fix_bytes)
    fix_path = os.path.join(tmpdir, "fixed_infeas_2392.cnf")
    with open(fix_path, "wb") as f:
        f.write(fix_bytes)
    print(f"[OK] fixed_infeas_2392.cnf rebuilt byte-for-byte: {fix_nv} vars, {len(fix_clauses)} clauses, "
          f"{len(fix_bytes)} bytes, SHA-256 {EXPECTED_FIX_CNF_SHA}")

    # ---- grouped_all2006.cnf ----
    FROLE = []
    UROLE = []
    for pi, (i, j) in enumerate(PAIRS):
        rm = [[] for _ in range(11)]
        for u, d in enumerate(fixed_data):
            w = d["w"]
            for r in range(11):
                if matches_role(w, i, j, r):
                    rm[r].append(u + 1)
                    break
        FROLE.append(rm)
        ur = [len(rm[r]) for r in range(11)]
        for d in free_adm:
            w = d["o"][0]
            for r in range(11):
                if matches_role(w, i, j, r):
                    ur[r] += 2
                    break
        UROLE.append(ur)
    CONFL = []
    for s in range(len(stype)):
        lst = [u for u, d in enumerate(fixed_data) if s in d["cov"]]
        for a in range(len(lst)):
            for b in range(a + 1, len(lst)):
                CONFL.append((lst[a] + 1, lst[b] + 1))
    CONFL = sorted(set(CONFL))

    def budget_R(x):
        Q = x[2] + 2 * x[3] + x[5] + 3 * x[6] + 2 * x[7] + 2 * x[8] + 4 * x[9] + 8 * x[10]
        C0 = 3 * x[6] + 4 * x[9] + 8 * x[10] + x[4] + 2 * x[7] + 2 * x[3] + 2 * x[5] + 2 * x[8] + 2 * x[2]
        C1 = 3 * x[6] + 4 * x[9] + 8 * x[10] + 2 * x[7] + 4 * x[3] + x[5] + 2 * x[8] + 2 * x[2]
        s16 = CAPS[16] - sum(ROWS[16][p] * x[p] for p in range(15))
        s17 = CAPS[17] - sum(ROWS[17][p] * x[p] for p in range(15))
        R = (3 * x[6], x[9], 2 * x[9], 4 * x[10], 2 * x[7], 2 * x[3], x[5], 2 * x[8], x[2], x[4], x[5])
        return (3850 - Q, 3960 - C0, 3960 - C1, s16, s17), R

    Cg = RefCircuit(0)
    for _ in range(N):
        Cg.newvar()
    for a, b in CONFL:
        Cg.add_clause(-a, -b)
    TB = []
    for p in range(15):
        fv = FTYPE[p]
        TB.append([] if not fv else ([fv[0]] if len(fv) == 1 else Cg.add_many(fv)))
    SB = []
    for q in range(11):
        occ = SHOCC[q]
        SB.append([] if not occ else ([occ[0]] if len(occ) == 1 else Cg.add_many(occ)))
    Z = []
    for pi in range(6):
        zr = []
        for r in range(11):
            fv = FROLE[pi][r]
            U = min(LOCMAX[r], UROLE[pi][r])
            if r in (4, 5, 6, 8, 9):
                assert len(fv) == 1 and U == 1
                zr.append([fv[0]])
            else:
                k = U.bit_length()
                bits = [Cg.newvar() for _ in range(k)]
                cmp_const(Cg, bits, U, ge=False)
                if fv:
                    fbits = Cg.add_many(fv) if len(fv) > 1 else [fv[0]]
                    assert len(bits) >= len(fbits), (pi, r, len(bits), len(fbits))
                    enforce_ge_bits(Cg, bits, fbits)
                    pf = parity(Cg, fv)
                    Cg.add_clause(-bits[0], pf)
                    Cg.add_clause(bits[0], -pf)
                else:
                    Cg.add_clause(-bits[0])
                zr.append(bits)
        Z.append(zr)
    for pi in range(6):
        Zp = Z[pi]
        for coeffs, cap in INEQS:
            terms = [(Zp[r], coeffs[r]) for r in range(11) if coeffs[r] and Zp[r]]
            bits = add_weighted_sum_bits(Cg, terms)
            cmp_const(Cg, bits, cap, ge=False)
    RB = []
    RPV = []
    for r in range(11):
        terms = [(Z[pi][r], 1) for pi in range(6) if Z[pi][r]]
        RB.append(add_weighted_sum_bits(Cg, terms))
        RPV.append(parity(Cg, [Z[pi][r][0] for pi in range(6) if Z[pi][r]]))
    BSB = []
    BPV = []
    for kk, (coeffs, const) in enumerate(SLVEC_EXPR):
        perpi = []
        oddlits = []
        for pi in range(6):
            terms = []
            for r in range(11):
                co = coeffs[r]
                if co and Z[pi][r]:
                    terms.append((Z[pi][r], co))
                    if co & 1:
                        oddlits.append(Z[pi][r][0])
            if terms:
                perpi.append(add_weighted_sum_bits(Cg, terms))
        sb = []
        for b in perpi:
            sb = Cg.add_bits(sb, b) if sb else list(b)
        BSB.append(sb)
        BPV.append(parity(Cg, oddlits))

    # zero-overflow bitwidth checks
    for p in range(15):
        assert (1 << len(TB[p])) - 1 >= len(FTYPE[p])
    for q in range(11):
        assert (1 << len(SB[q])) - 1 >= len(SHOCC[q])
    for r in range(11):
        max_r_sum = 6 * min(LOCMAX[r], UROLE[0][r])
        assert (1 << len(RB[r])) - 1 >= max_r_sum, (r, len(RB[r]), max_r_sum)
    for kk, (coeffs, const) in enumerate(SLVEC_EXPR):
        max_b_sum = 6 * sum(coeffs[r] * min(LOCMAX[r], UROLE[0][r]) for r in range(11))
        assert (1 << len(BSB[kk])) - 1 >= max_b_sum, (kk, len(BSB[kk]), max_b_sum)

    g_base_nv = Cg.nv
    g_base_ncl = len(Cg.clauses)
    cache = {}

    def cached_ge(key, bits, K):
        if K <= 0:
            return True
        cah = cache.setdefault(key, {})
        if K not in cah:
            cah[K] = ge_lit(Cg, bits, K)
        return cah[K]

    def cached_le(key, bits, U):
        g_ = cached_ge(key, bits, U + 1)
        return (not g_) if isinstance(g_, bool) else -g_

    def guard(s, lit):
        if lit is True:
            return
        if lit is False or lit is None:
            Cg.add_clause(-s)
            return
        Cg.add_clause(-s, lit)

    def add_relax_profile(x, s):
        B, R = budget_R(x)
        for p in range(15):
            fv = FTYPE[p]
            n = len(fv)
            U = min(n, x[p])
            L = max(0, x[p] - 2 * A2[p])
            tgt = x[p] & 1
            if L > U:
                guard(s, False)
                continue
            if not fv:
                if L > 0 or tgt:
                    guard(s, False)
                continue
            bits = TB[p]
            if L > 0:
                guard(s, cached_ge(("T", p), bits, L))
            guard(s, cached_le(("T", p), bits, U))
            pv = bits[0] if bits else False
            guard(s, pv if tgt else _not(pv))
        for q in range(11):
            slack = CAPS[q] - sum(ROWS[q][p] * x[p] for p in range(15))
            Fq = Fcap[q]
            L = max(0, Fq - slack)
            tgt = (Fq - slack) & 1
            occ = SHOCC[q]
            if L > Fq:
                guard(s, False)
                continue
            if not occ:
                if L > 0 or tgt:
                    guard(s, False)
                continue
            bits = SB[q]
            if L > 0:
                guard(s, cached_ge(("S", q), bits, L))
            guard(s, cached_le(("S", q), bits, Fq))
            pv = bits[0] if bits else False
            guard(s, pv if tgt else _not(pv))
        for r in range(11):
            if R[r] < 0:
                guard(s, False)
                continue
            if RB[r]:
                guard(s, cached_le(("R", r), RB[r], R[r]))
            pv = RPV[r]
            if pv is None:
                if R[r] & 1:
                    guard(s, False)
            else:
                guard(s, pv if (R[r] & 1) else _not(pv))
        for kk, (coeffs, const) in enumerate(SLVEC_EXPR):
            K = 6 * const - B[kk]
            guard(s, cached_ge(("B", kk), BSB[kk], K))
            pv = BPV[kk]
            if pv is None:
                if B[kk] & 1:
                    guard(s, False)
            else:
                guard(s, pv if (B[kk] & 1) else _not(pv))

    g_sels = []
    for idx in feas_idx:
        s = Cg.newvar()
        g_sels.append(s)
        add_relax_profile(profs[idx], s)
    Cg.add_clause(*g_sels)
    g_bytes = (f"p cnf {Cg.nv} {len(Cg.clauses)}\n" +
               "".join(" ".join(map(str, cl)) + " 0\n" for cl in Cg.clauses)).encode()
    assert Cg.nv == EXPECTED_GROUP_CNF_VARS, Cg.nv
    assert len(Cg.clauses) == EXPECTED_GROUP_CNF_CLAUSES, len(Cg.clauses)
    assert len(g_bytes) == EXPECTED_GROUP_CNF_BYTES, len(g_bytes)
    assert sha256_bytes(g_bytes) == EXPECTED_GROUP_CNF_SHA, sha256_bytes(g_bytes)
    group_path = os.path.join(tmpdir, "grouped_all2006.cnf")
    with open(group_path, "wb") as f:
        f.write(g_bytes)
    print(f"[OK] grouped_all2006.cnf rebuilt byte-for-byte: {Cg.nv} vars, {len(Cg.clauses)} clauses, "
          f"{len(g_bytes)} bytes, SHA-256 {EXPECTED_GROUP_CNF_SHA}")
    print(f"[OK] exact partition: {len(fix_sels)} fixed-infeas selectors (vars {fix_sels[0]}..{fix_sels[-1]}) + "
          f"{len(g_sels)} fixed-feasible selectors (vars {g_sels[0]}..{g_sels[-1]}) = 4398, zero gaps")

    build = dict(
        C_fix=C_fix, Cg=Cg, fix_sels=fix_sels, g_sels=g_sels,
        fix_base_nv=fix_base_nv, fix_base_ncl=fix_base_ncl,
        g_base_nv=g_base_nv, g_base_ncl=g_base_ncl,
        fixed_profile_ass=fixed_profile_ass, budget_R=budget_R,
        TB=TB, SB=SB, Z=Z, RB=RB, RPV=RPV, BSB=BSB, BPV=BPV,
        CONFL=CONFL, FROLE=FROLE, UROLE=UROLE, SHOCC=SHOCC,
        fix_path=fix_path, group_path=group_path,
        fix_nv=fix_nv, fix_ncl=len(fix_clauses),
        g_nv=Cg.nv, g_ncl=len(Cg.clauses),
        fix_bytes_len=len(fix_bytes), g_bytes_len=len(g_bytes),
    )
    print(f"[OK] CNFs rebuilt in {time.time()-t0:.2f}s")
    return build


def run_controls(fixed_data, free_adm, build):
    t0 = time.time()
    N = len(fixed_data)
    M = len(free_adm)

    # Independent dense planted sigma-invariant code
    used_sh = set()
    sel_f = []
    sel_w = []
    for u in reversed(range(N)):
        sh = set(shadows(fixed_data[u]["w"]))
        if not (sh & used_sh):
            sel_f.append(u)
            used_sh |= sh
    free_order = sorted(range(M), key=lambda j: (free_adm[j]["p"] not in (2, 3, 4, 5, 6, 7, 8, 9, 10), -j))
    for j in free_order:
        ss = set()
        for w in free_adm[j]["o"]:
            ss.update(shadows(w))
        if not (ss & used_sh):
            sel_w.append(j)
            used_sh |= ss
    planted_words = [fixed_data[u]["w"] for u in sel_f] + [w for j in sel_w for w in free_adm[j]["o"]]
    assert len(set(planted_words)) == len(planted_words) == len(sel_f) + 2 * len(sel_w)
    assert len(planted_words) >= 1000, len(planted_words)
    wset = set(planted_words)
    for w in planted_words:
        assert act_sigma(w) in wset
    check_sh = set()
    for w in planted_words:
        sw = set(shadows(w))
        assert not (sw & check_sh)
        check_sh |= sw
    assert check_sh == used_sh
    x0 = [0] * 15
    for u in sel_f:
        x0[fixed_data[u]["p"]] += 1
    for j in sel_w:
        x0[free_adm[j]["p"]] += 2
    x0 = tuple(x0)
    print(f"[OK] planted sigma-invariant code: {len(planted_words)} words "
          f"({len(sel_f)} fixed + 2*{len(sel_w)} free), {len(used_sh)} pairwise-disjoint shadows; x0={list(x0)}")

    z_planted = [[0] * 11 for _ in range(6)]
    f_planted = [[0] * 11 for _ in range(6)]
    for pi, (i, j) in enumerate(PAIRS):
        for r in range(11):
            z_planted[pi][r] = sum(1 for w in planted_words if matches_role(w, i, j, r))
            f_planted[pi][r] = sum(1 for u in sel_f if matches_role(fixed_data[u]["w"], i, j, r))
            assert z_planted[pi][r] >= f_planted[pi][r]
            assert (z_planted[pi][r] - f_planted[pi][r]) % 2 == 0
            assert z_planted[pi][r] <= min(LOCMAX[r], build["UROLE"][pi][r])

    # Parse rebuilt CNFs from disk (bytes SHA-verified equal to shipped files)
    nv_f_disk, cl_f_disk = parse_dimacs(build["fix_path"])
    nv_g_disk, cl_g_disk = parse_dimacs(build["group_path"])
    assert nv_f_disk == build["fix_nv"] and len(cl_f_disk) == build["fix_ncl"]
    assert nv_g_disk == build["g_nv"] and len(cl_g_disk) == build["g_ncl"]

    fix_sel_set = set(build["fix_sels"])
    shared_fix_disk = [cl for cl in cl_f_disk if not any(abs(l) in fix_sel_set for l in cl)]
    assert len(shared_fix_disk) == build["fix_base_ncl"]
    g_sel_set = set(build["g_sels"])
    shared_g_disk = [cl for cl in cl_g_disk if not any(abs(l) in g_sel_set for l in cl)]
    assert len(shared_g_disk) > build["g_base_ncl"]
    up_fix = UPEngine(shared_fix_disk, nv_f_disk)
    up_g = UPEngine(shared_g_disk, nv_g_disk)

    sel_f_set = set(u + 1 for u in sel_f)
    y_ass = [(u + 1) if ((u + 1) in sel_f_set) else -(u + 1) for u in range(N)]
    ass_x0_fix, imp_x0_fix = build["fixed_profile_ass"](x0)
    assert not imp_x0_fix
    val_f, conf = up_fix.propagate(y_ass + ass_x0_fix)
    assert not conf, "positive control A UP conflict"
    bad = sum(1 for cl in shared_fix_disk if not clause_satisfied(cl, val_f))
    assert bad == 0, f"positive A unsatisfied clauses: {bad}"
    print(f"[PASS] Positive Control A: planted code satisfies 100% of {len(shared_fix_disk)} shared clauses "
          f"of fixed_infeas_2392.cnf (UP conflict-free)")

    z_ass = []
    for pi in range(6):
        for r in range(11):
            bits = build["Z"][pi][r]
            val = z_planted[pi][r]
            for b_i, lit in enumerate(bits):
                z_ass.append(lit if ((val >> b_i) & 1) else -lit)
    val_g, conf = up_g.propagate(y_ass + z_ass)
    assert not conf, "positive control B UP conflict"
    bad = sum(1 for cl in shared_g_disk if not clause_satisfied(cl, val_g))
    assert bad == 0, f"positive B unsatisfied clauses: {bad}"

    def eval_bits(bits, val):
        v = 0
        for i, b in enumerate(bits):
            if b is None:
                continue
            s = val[abs(b)]
            if (b > 0 and s == 1) or (b < 0 and s == -1):
                v |= (1 << i)
        return v

    for p in range(15):
        got = eval_bits(build["TB"][p], val_g)
        want = sum(1 for u in sel_f if fixed_data[u]["p"] == p)
        assert got == want, (p, got, want)
    for q in range(11):
        got = eval_bits(build["SB"][q], val_g)
        want = sum(fixed_data[u]["fcv"][q] for u in sel_f)
        assert got == want, (q, got, want)
    B0, R0 = build["budget_R"](x0)
    for r in range(11):
        got = eval_bits(build["RB"][r], val_g)
        want = sum(z_planted[pi][r] for pi in range(6))
        assert got == want and got <= R0[r] and (R0[r] - got) % 2 == 0
        pv = build["RPV"][r]
        if pv is not None:
            s_r = val_g[abs(pv)]
            truth = (s_r == 1) if pv > 0 else (s_r == -1)
            assert truth == bool(R0[r] & 1)
    for kk, (coeffs, const) in enumerate(SLVEC_EXPR):
        got = eval_bits(build["BSB"][kk], val_g)
        want = sum(coeffs[r] * z_planted[pi][r] for pi in range(6) for r in range(11))
        assert got == want and got >= 6 * const - B0[kk] and (got - B0[kk]) % 2 == 0
        pv = build["BPV"][kk]
        if pv is not None:
            s = val_g[abs(pv)]
            truth = (s == 1) if pv > 0 else (s == -1)
            assert truth == bool(B0[kk] & 1)
    print(f"[PASS] Positive Control B: planted (y,z) satisfies 100% of {len(shared_g_disk)} selector-free clauses "
          f"of grouped_all2006.cnf; TB/SB/RB/RPV/BSB/BPV match exact planted integers")

    # 8 corrupted negative controls: ALL immediate UP conflicts
    def assert_conflict(up, ass, label):
        _, conf = up.propagate(ass)
        assert conf, f"{label} did NOT produce immediate UP conflict"
        print(f"[PASS] {label}: immediate UP conflict")

    # Neg 1: fixed shadow collision (direct conflict on BOTH CNFs)
    a_c, b_c = build["CONFL"][0]
    bad1 = list(y_ass)
    bad1[a_c - 1] = a_c
    bad1[b_c - 1] = b_c
    assert_conflict(up_fix, bad1, "Neg 1a fixed shadow collision on fixed_infeas_2392.cnf")
    assert_conflict(up_g, bad1, "Neg 1b fixed shadow collision on grouped_all2006.cnf")

    # Neg 2: wrong fixed type-count parity
    x_bad_par = list(x0)
    p_par = max(range(15), key=lambda p: (x0[p], -p))
    x_bad_par[p_par] += 1
    ass_bad2, imp2 = build["fixed_profile_ass"](tuple(x_bad_par))
    assert not imp2
    assert_conflict(up_fix, y_ass + ass_bad2, f"Neg 2 wrong fixed type-count parity (type {p_par})")

    # Neg 3: INEQ 4 violation H+D=2 > 1 on grouped base
    v_H = build["Z"][0][4][0]
    v_D = build["Z"][0][9][0]
    assert_conflict(up_g, [v_H, v_D], "Neg 3 INEQ 4 violation H+D=2>1")

    # Neg 4: INEQ 0 violation 2*a+B+Pv=10 > 9 on grouped base
    neg4_ass = [
        -build["Z"][0][0][0], -build["Z"][0][0][1], build["Z"][0][0][2],
        build["Z"][0][5][0],
        build["Z"][0][10][0], -build["Z"][0][10][1], -build["Z"][0][10][2], -build["Z"][0][10][3],
    ]
    assert_conflict(up_g, neg4_ass, "Neg 4 INEQ 0 violation 2*a+B+Pv=10>9")

    # Neg 5: role parity mismatch z[0][0] != f[0][0] mod 2
    neg5_ass = list(y_ass) + [(-(build["Z"][0][0][0]) if (z_planted[0][0] & 1) else build["Z"][0][0][0])]
    assert_conflict(up_g, neg5_ass, "Neg 5 role parity mismatch z[0][0] != f[0][0] (mod 2)")

    # Neg 6: enforce_ge_bits violation z=0 < f>=1
    found_f_pos = None
    for pi in range(6):
        for r in (0, 1, 3, 7, 10):
            if f_planted[pi][r] >= 1:
                found_f_pos = (pi, r)
                break
        if found_f_pos:
            break
    assert found_f_pos is not None
    pi_t, r_t = found_f_pos
    neg6_ass = list(y_ass) + [-lit for lit in build["Z"][pi_t][r_t]]
    assert_conflict(up_g, neg6_ass, f"Neg 6 enforce_ge_bits violation z[{pi_t}][{r_t}]=0 < f={f_planted[pi_t][r_t]}")

    # Neg 7: global RPV[0] parity corruption
    pv0 = build["RPV"][0]
    neg7_ass = y_ass + z_ass + [(-pv0 if (R0[0] & 1) else pv0)]
    assert_conflict(up_g, neg7_ass, "Neg 7 global RPV[0] parity corruption")

    # Neg 8: global BPV[0] parity corruption
    bpv0 = build["BPV"][0]
    neg8_ass = y_ass + z_ass + [(-bpv0 if (B0[0] & 1) else bpv0)]
    assert_conflict(up_g, neg8_ass, "Neg 8 global BPV[0] parity corruption")

    print(f"[OK] dense planted positive + 8 corrupted negative controls PASSED in {time.time()-t0:.2f}s")


def verify_certs(cnf_paths, mini_drat, tmpdir):
    t0 = time.time()
    cases = [
        ("certs/fixed_infeas_2392_kis.core.drat.xz",
         EXPECTED_KIS_XZ_BYTES, EXPECTED_KIS_XZ_SHA,
         EXPECTED_KIS_DRAT_BYTES, EXPECTED_KIS_DRAT_SHA,
         "fixed_infeas_2392.cnf", (37619, 4474, 0, 33145)),
        ("certs/grouped_all2006.trim.drat.xz",
         EXPECTED_GROUP_XZ_BYTES, EXPECTED_GROUP_XZ_SHA,
         EXPECTED_GROUP_DRAT_BYTES, EXPECTED_GROUP_DRAT_SHA,
         "grouped_all2006.cnf", (245412, 85376, 0, 160036)),
    ]
    drat_trim = shutil.which("drat-trim")
    for rel, xz_size, xz_sha, drat_size, drat_sha, cnf_name, expected_counts in cases:
        arch = os.path.join(HERE, rel)
        assert os.path.getsize(arch) == xz_size, (rel, os.path.getsize(arch))
        assert sha256_file(arch) == xz_sha, (rel, sha256_file(arch))
        out_drat = os.path.join(tmpdir, os.path.basename(rel)[:-3])
        h = hashlib.sha256()
        total = 0
        with lzma.open(arch, "rb") as fin, open(out_drat, "wb") as fout:
            while True:
                chunk = fin.read(1 << 20)
                if not chunk:
                    break
                h.update(chunk)
                total += len(chunk)
                fout.write(chunk)
        assert total == drat_size, (rel, total)
        assert h.hexdigest() == drat_sha, (rel, h.hexdigest())
        cnf_path = cnf_paths[cnf_name]
        proc = subprocess.run([mini_drat, cnf_path, out_drat], capture_output=True, text=True, timeout=1200)
        out = (proc.stdout or "") + (proc.stderr or "")
        assert proc.returncode == 0, f"mini_drat failed on {rel}: rc={proc.returncode} {out[-500:]}"
        m = re.search(r"MINI_DRAT_VERIFIED steps=(\d+) rup=(\d+) rat=(\d+) del=(\d+)", out)
        assert m, f"mini_drat unparseable output: {out[-500:]}"
        steps, rup, rat, dele = map(int, m.groups())
        assert rat == 0, f"nonzero RAT on {rel}: {rat}"
        assert (steps, rup, rat, dele) == expected_counts, (rel, (steps, rup, rat, dele), expected_counts)
        print(f"[OK] {rel}: {xz_size} bytes (SHA {xz_sha[:16]}...) -> {drat_size} bytes (SHA {drat_sha[:16]}...); "
              f"mini_drat rc=0 rat=0 (steps={steps}, rup={rup}, del={dele})")
        if drat_trim:
            q = subprocess.run([drat_trim, cnf_path, out_drat, "-U"], capture_output=True, text=True, timeout=1200)
            qout = (q.stdout or "") + (q.stderr or "")
            assert q.returncode == 0 and "s VERIFIED" in qout and "0 RAT lemmas in core" in qout, \
                f"drat-trim -U failed on {rel}: {qout[-500:]}"
            print(f"[OK] drat-trim -U: s VERIFIED, 0 RAT lemmas in core ({rel})")
        else:
            print(f"[INFO] drat-trim not found on PATH; skipped optional drat-trim -U ({rel})")
        try:
            os.remove(out_drat)
        except OSError:
            pass
    print(f"[OK] cert verification completed in {time.time()-t0:.2f}s")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--mini-drat", required=True, help="path to compiled mini_drat binary")
    args = ap.parse_args()
    t0 = time.time()

    W7, W6, W5, ROWS, CAPS, profs, w_info = build_raw_and_profiles()
    gadget_audit()
    fixed_data, free_adm, sh_orbits, sh_orb_of, stype, Fcap, N, M, A2, FTYPE = \
        build_orbits_fixed(W7, W6, ROWS, CAPS)
    infeas_idx, feas_idx, comps, comp_opts = classify_fixed_profiles(
        profs, fixed_data, free_adm, sh_orbits, stype, Fcap, ROWS, CAPS, A2, FTYPE)

    tmpdir = tempfile.mkdtemp(prefix="c2_2e4_1769_replay_")
    try:
        build = rebuild_cnfs(profs, fixed_data, free_adm, sh_orbits, stype, Fcap, ROWS, CAPS, N, A2, FTYPE,
                             infeas_idx, feas_idx, tmpdir)
        run_controls(fixed_data, free_adm, build)
        verify_certs({ "fixed_infeas_2392.cnf": build["fix_path"],
                       "grouped_all2006.cnf": build["group_path"] },
                     args.mini_drat, tmpdir)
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
    print(f"\nALL C_2(2^4,1^3) CHECKS PASSED in {time.time()-t0:.2f}s")


if __name__ == "__main__":
    main()
