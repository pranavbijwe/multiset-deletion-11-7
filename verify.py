#!/usr/bin/env python3
"""Exact verifier for the certificate M(11,7) <= 1772.

Standard library only. No randomness, floating point, or network access.
Run:
    python3 verify.py             # verify rows, bounds, and dual certificate
    python3 verify.py --emit-lean # print byte-exact Check.lean
"""
from collections import Counter
from itertools import combinations
from math import factorial
import sys


def parts(n, cap=None):
    if cap is None or cap > n:
        cap = n
    if n == 0:
        yield ()
        return
    for k in range(min(n, cap), 0, -1):
        for rest in parts(n - k, k):
            yield (k,) + rest


def orbit_size(p, alphabet=11):
    """Number of length-alphabet multisets with positive-part type p."""
    denom = 1
    for m in Counter(p).values():
        denom *= factorial(m)
    return factorial(alphabet) // factorial(alphabet - len(p)) // denom


def shadow_coeff(p, q):
    """Number of positive coordinates of a type-p word whose decrement has type q."""
    out = 0
    for i in range(len(p)):
        v = list(p)
        v[i] -= 1
        t = tuple(sorted((x for x in v if x), reverse=True))
        out += (t == q)
    return out


def pair_decrement_coeff(p, q, singleton_endpoints=False):
    """Unordered pairs of distinct coordinates whose double decrement has type q."""
    out = 0
    for i, j in combinations(range(len(p)), 2):
        if singleton_endpoints and (p[i] != 1 or p[j] != 1):
            continue
        v = list(p)
        v[i] -= 1
        v[j] -= 1
        t = tuple(sorted((x for x in v if x), reverse=True))
        out += (t == q)
    return out


def dot(a, b):
    assert len(a) == len(b)
    return sum(x * y for x, y in zip(a, b))


def build_rows():
    p7 = list(parts(7))
    q6 = list(parts(6))
    assert len(p7) == 15 and len(q6) == 11
    assert p7 == [
        (7,), (6, 1), (5, 2), (5, 1, 1), (4, 3), (4, 2, 1),
        (4, 1, 1, 1), (3, 3, 1), (3, 2, 2), (3, 2, 1, 1),
        (3, 1, 1, 1, 1), (2, 2, 2, 1), (2, 2, 1, 1, 1),
        (2, 1, 1, 1, 1, 1), (1, 1, 1, 1, 1, 1, 1),
    ]
    assert q6 == [
        (6,), (5, 1), (4, 2), (4, 1, 1), (3, 3), (3, 2, 1),
        (3, 1, 1, 1), (2, 2, 2), (2, 2, 1, 1), (2, 1, 1, 1, 1),
        (1, 1, 1, 1, 1, 1),
    ]

    A, B = [], []
    for q in q6:
        A.append([shadow_coeff(p, q) for p in p7])
        B.append(orbit_size(q))
    assert sum(B[:11]) == 8008  # C(11+6-1, 6) = C(16, 6)

    for q, restricted, matching_cap in [
        ((4, 1), False, 5),
        ((3, 2), False, 5),
        ((3, 2), True, 4),
        ((2, 2, 1), False, 5),
    ]:
        A.append([pair_decrement_coeff(p, q, restricted) for p in p7])
        B.append(orbit_size(q) * matching_cap)
    assert B[11:15] == [550, 550, 440, 2475]

    # Row 15: x6 + x9 + 3*x10 <= 1122.
    A.append([
        1 if p == (4, 1, 1, 1) else
        1 if p == (3, 2, 1, 1) else
        3 if p == (3, 1, 1, 1, 1) else 0
        for p in p7
    ])
    B.append(1122)
    assert len(A) == 16 and all(len(row) == 15 for row in A)
    return p7, A, B


def check_local_bounds():
    # Ordered-pair cut: 2a<=9, 2c<=9, e<=9, a+c+e+3g<=36 => a+c+e+2g<=29.
    for a in range(5):
        for c in range(5):
            for e in range(10):
                for g in range(13):
                    if a + c + e + 3 * g <= 36:
                        assert a + c + e + 2 * g <= 29
    # Fixed-symbol cut: G+J+4K<=120 and 3G+3J+8K<=290 => G+J+3K<=102.
    for K in range(31):
        first = (290 - 8 * K) // 3
        second = 120 - 4 * K
        assert min(first, second) + 3 * K <= 102


def check_upper():
    p7, A, B = build_rows()
    check_local_bounds()

    W = [210, 52, 113, 0, 76, 23, 21, 72, 0, 36, 30, 53, 21, 0, 46, 30]
    assert all(w >= 0 for w in W)
    assert all(v >= 0 for v in B)
    assert all(c >= 0 for row in A for c in row)
    assert dot(W, B) == 372240
    assert 210 * 1773 == 372330
    assert dot(W, B) < 210 * 1773

    # Coefficient order is the partition order above:
    # x0=(7), x1=(6,1), x2=(5,2), x3=(5,1,1), ...
    coeffs = [sum(W[r] * A[r][i] for r in range(16)) for i in range(15)]
    assert coeffs == [210, 262, 218] + [210] * 12
    assert coeffs[1] == 210 + 52 and coeffs[2] == 210 + 8
    return p7, A, B, W, coeffs


def emit_lean():
    p7, A, B, W, _ = check_upper()
    names = "abcdefghijklmno"

    def expr(row):
        return " + ".join(
            (str(x) + "*" if x > 1 else "") + n
            for x, n in zip(row, names) if x
        )

    lines = [
        "import Std",
        "theorem pairBound (a c e g : Nat) (ha : 2*a ≤ 9) (hc : 2*c ≤ 9)",
        "    (he : e ≤ 9) (hs : a+c+e+3*g ≤ 36) : a+c+e+2*g ≤ 29 := by",
        "  by_cases h : g ≤ 6 <;> omega",
        "",
        "theorem symbolBound (g j k : Nat) (hs : g+j+4*k ≤ 120)",
        "    (hp : 3*g+3*j+8*k ≤ 290) : g+j+3*k ≤ 102 := by",
        "  by_cases h : k ≤ 17 <;> omega",
        "",
        "theorem bound (a b c d e f g h i j k l m n o : Nat)",
    ]
    for ix, (row, rhs, w) in enumerate(zip(A, B, W)):
        if w:
            lines.append(f"    (r{ix} : {expr(row)} ≤ {rhs})")
    lines.append("    : " + " + ".join(names) + " ≤ 1772 := by")
    for ix, w in enumerate(W):
        if w:
            lines.append(f"  have h{ix} := Nat.mul_le_mul_left {w} r{ix}")
    terms = [f"h{ix}" for ix, w in enumerate(W) if w]
    while len(terms) > 1:
        terms[:2] = [f"(Nat.add_le_add {terms[0]} {terms[1]})"]
    lines.append(f"  have total := {terms[0]}")
    lines.append("  clear " + " ".join(
        f"r{i} h{i}" for i, w in enumerate(W) if w))
    lines.append("  lia")
    lines.append("#print axioms pairBound")
    lines.append("#print axioms symbolBound")
    lines.append("#print axioms bound")
    return "\n".join(lines) + "\n"


def main(argv):
    if "--emit-lean" in argv:
        sys.stdout.write(emit_lean())
        return 0
    p7, A, B, W, coeffs = check_upper()
    print("UPPER_CERTIFICATE_OK rows=%d types=%d weighted_RHS=%d 210*1773=%d"
          % (len(A), len(p7), dot(W, B), 210 * 1773))
    print("COEFFICIENTS x0..x14 = " + " ".join(map(str, coeffs)))
    print("LOCAL_CUTS_OK pairBound=29 symbolBound=102")
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
