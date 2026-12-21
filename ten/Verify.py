#!/usr/bin/env python3
"""Exact independent verifier for the proof of M(10,7) <= 1161.

Python standard library only.  All assertions are enabled (the script also
checks __debug__ explicitly).  Every combinatorial count is obtained from
concrete enumeration of multisets; the global algebra is checked coefficient
by coefficient as a sparse polynomial identity.
"""

assert __debug__, "Run Python without -O: this proof verifier relies on assertions."

from collections import Counter
from copy import deepcopy
from itertools import combinations_with_replacement
from math import factorial

SYMBOLS = 10
LENGTH = 7
SHADOW_LENGTH = LENGTH - 1
TRIPLE_CAP = 13
TOTAL_WEIGHTED_CAPACITY = 34890
D_MIN = 10
BOUND = 1161


def pattern(word):
    """Partition of the multiplicities of a multiset, as a string."""
    return "".join(map(str, sorted(Counter(word).values(), reverse=True)))


def pattern_capacity(p):
    """Number of size-6 multisets on 10 symbols having pattern p."""
    parts = [int(ch) for ch in p]
    assert sum(parts) == SHADOW_LENGTH
    denom = 1
    for m in Counter(parts).values():
        denom *= factorial(m)
    num = 1
    for i in range(len(parts)):
        num *= SYMBOLS - i
    return num // denom


# Weight of a six-element shadow pattern in the weighted counting identity.
WEIGHTS = {
    "6": 30,
    "51": 12,
    "42": 18,
    "411": 8,
    "33": 12,
    "321": 9,
    "3111": 6,
    "222": 12,
    "2211": 6,
    "21111": 6,
    "111111": 0,
}

# Excess of a seven-element codeword pattern in the per-word weighted identity:
# sum of shadow weights + 30*[word is a 7-set] = 30 + excess.
EXCESS = {"61": 12, "421": 5, "511": 2}

# Local shadow rows.  Each entry is:
#   (shadow_pattern, multiplicity_of_fixed_symbol, used_roles, slack_letter, capacity)
# used_roles maps a role letter to its coefficient in the row.
LOCAL_ROWS = [
    ("51", 1, {"j": 1, "d": 1, "a": 1}, "p", 9),
    ("51", 5, {"i": 1, "c": 1, "b": 2}, "q", 9),
    ("42", 2, {"d": 1, "e": 1, "g": 1}, "r", 9),
    ("42", 4, {"c": 1, "f": 1, "h": 1}, "s", 9),
    ("411", 1, {"a": 1, "g": 1, "k": 1, "l": 2}, "t", 72),
    ("33", 3, {"e": 1, "f": 1, "m": 1}, "u", 9),
    ("321", 3, {"h": 1, "m": 1, "n": 2, "z": 2}, "v", 72),
]

# Fifteen role letters for a fixed symbol: pattern/multiplicity of that symbol.
LETTER_ROLES = {
    "i": "61/6",
    "j": "61/1",
    "a": "511/1",
    "b": "511/5",
    "c": "52/5",
    "d": "52/2",
    "e": "43/3",
    "f": "43/4",
    "g": "421/2",
    "h": "421/4",
    "k": "421/1",
    "l": "4111/1",
    "m": "331/3",
    "n": "322/3",
    "z": "3211/3",
}
ROLE_LETTERS = {role: letter for letter, role in LETTER_ROLES.items()}
ODD_ROLE_LETTERS = {"i", "j", "k"}

# Global shadow equations (used plus unused = capacity) and triple slack row.
# Each row is a sparse linear equation (lhs_poly, rhs, weight).
GLOBAL_ROWS = {
    "a": ({"x7": 1, "x61": 1, "s6": 1}, 10, 30),
    "b": ({"x61": 1, "x52": 1, "x511": 2, "s51": 1}, 90, 12),
    "c": ({"x52": 1, "x43": 1, "x421": 1, "s42": 1}, 90, 18),
    "d": ({"x511": 1, "x421": 1, "x4111": 3, "s411": 1}, 360, 8),
    "e": ({"x43": 1, "x331": 1, "s33": 1}, 45, 12),
    "f": ({"x421": 1, "x331": 2, "x322": 2, "x3211": 2, "s321": 1}, 720, 9),
    "g": ({"x4111": 1, "x3211": 1, "x31111": 4, "s3111": 1}, 840, 6),
    "h": ({"x322": 1, "x2221": 1, "s222": 1}, 120, 12),
    "i": ({"x3211": 1, "x2221": 3, "x22111": 3, "s2211": 1}, 1260, 6),
    "j": ({"x31111": 1, "x22111": 2, "x211111": 5, "s21111": 1}, 1260, 6),
    "l": ({"x1111111": 1, "pk": 1}, 13, 30),
}
GLOBAL_WEIGHTS = {name: row[2] for name, row in GLOBAL_ROWS.items()}

N_POLY = {
    name: 1
    for name in (
        "x7", "x61", "x52", "x511", "x43", "x421", "x4111", "x331",
        "x322", "x3211", "x31111", "x2221", "x22111", "x211111", "x1111111",
    )
}
D_POLY = {
    "x61": 2, "x421": 1, "s51": 2, "s42": 2, "s411": 2, "s33": 2, "s321": 1,
}
R_POLY = {
    "s6": 30, "s51": 4, "s42": 10, "s33": 4, "s321": 5, "s3111": 6,
    "s222": 12, "s2211": 6, "s21111": 6, "pk": 30,
    "x61": 4, "x421": 1, "x511": 2,
}


def poly_add(*polys):
    out = Counter()
    for p in polys:
        out.update(p)
    return {v: c for v, c in out.items() if c}


def poly_scale(poly, k):
    if k == 0:
        return {}
    return {v: c * k for v, c in poly.items()}


def poly_equal(p, q):
    return poly_add(p, poly_scale(q, -1)) == {}


def words(d):
    return list(combinations_with_replacement(range(SYMBOLS), d))


def check_capacity_table(local_rows=LOCAL_ROWS):
    """Check global and fixed-symbol local capacities by direct enumeration."""
    w6 = words(SHADOW_LENGTH)
    global_caps = Counter(pattern(w) for w in w6)
    all_six_patterns = {pattern(w) for w in w6}
    assert len(w6) == 5005
    assert len(all_six_patterns) == 11
    for p in all_six_patterns:
        assert global_caps[p] == pattern_capacity(p), p
    # Every size-6 multiset belongs to exactly one of the eleven patterns.
    assert sum(global_caps[p] for p in set(WEIGHTS)) == len(w6)

    # Local capacities for each fixed symbol and each selected (pattern, mult).
    for a in range(SYMBOLS):
        local_caps = Counter((pattern(w), w.count(a)) for w in w6)
        for q, r, _expr, _slack, cap in local_rows:
            assert local_caps[(q, r)] == cap, (a, q, r, local_caps[(q, r)], cap)
    return global_caps


def check_local_rows(local_rows=LOCAL_ROWS):
    """Check the seven selected fixed-symbol shadow rows for all words and symbols."""
    for w in words(LENGTH):
        shadows = {w[:j] + w[j + 1:] for j in range(LENGTH)}
        assert len(shadows) == len(set(w))
        for a in range(SYMBOLS):
            local_counts = Counter(
                (pattern(y), y.count(a)) for y in shadows
            )
            role = f"{pattern(w)}/{w.count(a)}"
            letter = ROLE_LETTERS.get(role)
            for q, r, expr, _slack, _cap in local_rows:
                expected = sum(
                    coeff for l, coeff in expr.items() if l == letter
                )
                actual = local_counts[(q, r)]
                assert actual == expected, (w, a, q, r, actual, expected)


def check_local_parity_algebra(local_rows=LOCAL_ROWS):
    """Check that summing the seven local rows gives coefficients 1 (odd roles)
    and 2 (all other roles), with odd capacity 189; and derive D."""
    cap_sum = sum(row[4] for row in local_rows)
    assert cap_sum == 189 and cap_sum % 2 == 1
    letter_coeff = Counter()
    for _q, _r, expr, _slack, _cap in local_rows:
        letter_coeff.update(expr)
    assert set(letter_coeff) == set(LETTER_ROLES)
    for letter, coeff in letter_coeff.items():
        if letter in ODD_ROLE_LETTERS:
            assert coeff % 2 == 1, (letter, coeff)
        else:
            assert coeff % 2 == 0, (letter, coeff)
    # Summing the odd part (odd-coefficient roles plus all seven slacks)
    # over the ten symbols must give the D polynomial used in the proof.
    derived_D = Counter()
    for p in sorted({pattern(w) for w in words(LENGTH)}):
        mults = Counter(map(int, p))
        for r, how_many_symbols in mults.items():
            letter = ROLE_LETTERS.get(f"{p}/{r}")
            if letter in ODD_ROLE_LETTERS:
                derived_D["x" + p] += how_many_symbols
    # For a shadow pattern Q, a row slack with fixed multiplicity r is
    # contributed once for each symbol of multiplicity r in Q.
    for q, r, _expr, _slack, _cap in local_rows:
        how_many = [int(ch) for ch in q].count(int(r))
        assert how_many >= 1
        derived_D["s" + q] += how_many
    assert dict(derived_D) == D_POLY, (dict(derived_D), D_POLY)


def check_word_weight_identity(weights=WEIGHTS, excess=EXCESS):
    """Check sum of distinct-deletion shadow weights (+ triple term) per word."""
    for w in words(LENGTH):
        shadows = {w[:j] + w[j + 1:] for j in range(LENGTH)}
        shadow_weight = sum(weights[pattern(y)] for y in shadows)
        triple_term = 30 if len(set(w)) == LENGTH else 0
        assert shadow_weight + triple_term == 30 + excess.get(pattern(w), 0), (
            w, pattern(w), shadow_weight, triple_term
        )


def check_weighted_total(weights=WEIGHTS, triple_cap=TRIPLE_CAP):
    """Check weighted capacity total from concrete capacities and triple cap."""
    caps = Counter(pattern(w) for w in words(SHADOW_LENGTH))
    total = sum(weights[p] * c for p, c in caps.items()) + 30 * triple_cap
    assert total == TOTAL_WEIGHTED_CAPACITY, total
    # Triple cap: pairwise-intersecting-in-at-most-one triples on 10 points.
    assert 3 * triple_cap <= SYMBOLS * ((SYMBOLS - 1) // 2)
    assert 3 * (triple_cap + 1) > SYMBOLS * ((SYMBOLS - 1) // 2)


def check_global_algebra(global_rows=GLOBAL_ROWS, weights=GLOBAL_WEIGHTS):
    """Check global weighted identity coefficient-by-coefficient."""
    weighted_lhs = Counter()
    weighted_rhs = 0
    for name, (lhs, rhs, _row_weight) in global_rows.items():
        wt = weights[name]
        weighted_lhs.update(poly_scale(lhs, wt))
        weighted_rhs += wt * rhs
    weighted_lhs = {v: c for v, c in weighted_lhs.items() if c}
    assert weighted_rhs == TOTAL_WEIGHTED_CAPACITY, weighted_rhs

    # The weighted row sum must equal 30*N + 4*D + R identically.
    target = poly_add(
        poly_scale(N_POLY, 30),
        poly_scale(D_POLY, 4),
        R_POLY,
    )
    assert poly_equal(weighted_lhs, target), poly_add(
        weighted_lhs, poly_scale(target, -1)
    )


def check_final_arithmetic(total=TOTAL_WEIGHTED_CAPACITY, d_min=D_MIN, bound=BOUND):
    """Check the integer conclusion 30N <= total - 4*d_min < 30*(bound+1)."""
    upper = total - 4 * d_min
    assert upper == 34850, upper
    assert 30 * bound <= upper < 30 * (bound + 1), (bound, upper)
    assert upper // 30 == bound


def main():
    check_capacity_table()
    check_local_rows()
    check_local_parity_algebra()
    check_word_weight_identity()
    check_weighted_total()
    check_global_algebra()
    check_final_arithmetic()
    print("PASS: exact capacity, local-shadow, parity, weighted, global-algebra,")
    print("PASS: and arithmetic checks all succeeded (11440 size-7 words, 5005 size-6 multisets).")


if __name__ == "__main__":
    main()
