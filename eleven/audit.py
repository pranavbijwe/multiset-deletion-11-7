#!/usr/bin/env python3
"""Exact Python/SymPy audit for 1768 <= M(11,7) <= 1769.

The script works from first principles:
  * builds the shadow-count and matching rows from partitions;
  * checks the ordered-pair incidence identities by enumerating all 19,448
    size-seven multisets on eleven symbols;
  * verifies the weighted row identities and the exact 1770 enumeration;
  * verifies the checksum code witness of size 1768 and all of its 8,008 shadows.

Run with assertions enabled (plain `python3 audit.py`).
"""
from itertools import combinations, combinations_with_replacement
from math import comb, factorial
import sympy as sp

assert __debug__, "run without -O so that assertions are active"


# ---------- partitions, capacities, decrements ----------
def parts(n, high=None):
    if n == 0:
        yield ()
        return
    if high is None or high > n:
        high = n
    for k in range(high, 0, -1):
        for rest in parts(n - k, k):
            yield (k,) + rest


def capacity(part, alphabet=11):
    """Number of multisets of this type on an alphabet of given size."""
    length = len(part)
    value = factorial(alphabet) // factorial(alphabet - length)
    for value_part in set(part):
        value //= factorial(part.count(value_part))
    return value


def decrement(part, positions):
    positions = set(positions)
    out = [v - (i in positions) for i, v in enumerate(part)]
    return tuple(sorted((v for v in out if v > 0), reverse=True))


TYPES7 = list(parts(7))
TYPES6 = list(parts(6))
assert TYPES7 == [
    (7,), (6, 1), (5, 2), (5, 1, 1), (4, 3), (4, 2, 1), (4, 1, 1, 1),
    (3, 3, 1), (3, 2, 2), (3, 2, 1, 1), (3, 1, 1, 1, 1), (2, 2, 2, 1),
    (2, 2, 1, 1, 1), (2, 1, 1, 1, 1, 1), (1, 1, 1, 1, 1, 1, 1),
]
assert TYPES6 == [
    (6,), (5, 1), (4, 2), (4, 1, 1), (3, 3), (3, 2, 1),
    (3, 1, 1, 1), (2, 2, 2), (2, 2, 1, 1), (2, 1, 1, 1, 1),
    (1, 1, 1, 1, 1, 1),
]
assert len(TYPES7) == 15 and len(TYPES6) == 11
assert sum(capacity(p) for p in TYPES7) == comb(17, 7) == 19448


def single_deletion_row(shadow_type):
    row = []
    for word_type in TYPES7:
        count = sum(
            1 for i in range(len(word_type))
            if decrement(word_type, (i,)) == shadow_type
        )
        row.append(count)
    return row


def matching_row(residual_type, outside_singletons=False):
    row = []
    for word_type in TYPES7:
        count = 0
        for pair in combinations(range(len(word_type)), 2):
            if outside_singletons and not all(word_type[k] == 1 for k in pair):
                continue
            if decrement(word_type, pair) == residual_type:
                count += 1
        row.append(count)
    return row


# Rows 0..10: shadows of size six.
rows = [single_deletion_row(q) for q in TYPES6]
bounds = [capacity(q) for q in TYPES6]
assert sum(bounds) == comb(16, 6) == 8008

# Rows 11..14: matchings on a size-five residual.
for residual, outside in [((4, 1), False), ((3, 2), False),
                          ((3, 2), True), ((2, 2, 1), False)]:
    rows.append(matching_row(residual, outside_singletons=outside))
    bounds.append(capacity(residual) * (4 if outside else 5))
assert bounds[11:15] == [550, 550, 440, 2475]

# Rows 15..17: fixed-symbol and ordered-pair consequences.
row15 = [0] * 15
row15[6] = 1
row15[9] = 1
row15[10] = 3
row16 = [0, 0, 1, 2, 1, 2, 3, 4, 2, 5, 8, 0, 0, 0, 0]
row17 = [0, 0, 1, 2, 1, 2, 3, 2, 2, 3, 4, 0, 0, 0, 0]
rows.extend([row15, row16, row17])
bounds.extend([1122, 4400, 2750])
assert len(rows) == 18 and all(len(r) == 15 for r in rows)

# ---------- independent incidence check over all concrete words ----------
role_names = ["a", "c", "e", "g", "H", "B", "F", "I", "C", "D", "P"]
role_vectors = {name: [0] * 15 for name in role_names}
type_index = {p: i for i, p in enumerate(TYPES7)}

for word in combinations_with_replacement(range(11), 7):
    mult = [0] * 11
    for symbol in word:
        mult[symbol] += 1
    present = [s for s in range(11) if mult[s] > 0]
    word_type = tuple(sorted((mult[s] for s in present), reverse=True))
    t = type_index[word_type]
    for i in present:
        p = mult[i]
        for j in present:
            if i == j:
                continue
            q = mult[j]
            if t == 6 and p == 4 and q == 1:
                role_vectors["a"][t] += 1
            if t == 9 and p == 3 and q == 2:
                role_vectors["c"][t] += 1
            if t == 9 and p == 3 and q == 1:
                role_vectors["e"][t] += 1
            if t == 10 and p == 3 and q == 1:
                role_vectors["g"][t] += 1
            if t == 7 and p == 3 and q == 3:
                role_vectors["H"][t] += 1
            if t == 3 and p == 5 and q == 1:
                role_vectors["B"][t] += 1
            if t == 5 and p == 4 and q == 2:
                role_vectors["F"][t] += 1
            if t == 8 and p == 3 and q == 2:
                role_vectors["I"][t] += 1
            if t == 2 and p == 5 and q == 2:
                role_vectors["C"][t] += 1
            if t == 4 and p == 4 and q == 3:
                role_vectors["D"][t] += 1
            if t == 5 and p == 4 and q == 1:
                role_vectors["P"][t] += 1

expected_role_totals = {
    "a": (6, 3), "c": (9, 1), "e": (9, 2), "g": (10, 4),
    "H": (7, 2), "B": (3, 2), "F": (5, 1), "I": (8, 2),
    "C": (2, 1), "D": (4, 1), "P": (5, 1),
}
for name, (t, value) in expected_role_totals.items():
    expected = [0] * 15
    expected[t] = value * capacity(TYPES7[t])
    assert role_vectors[name] == expected, (name, role_vectors[name], expected)

role_coefficients = {
    name: [role_vectors[name][t] // capacity(TYPES7[t]) for t in range(15)]
    for name in role_names
}


def linear_combination(coefficients):
    out = [0] * 15
    for name, coeff in coefficients.items():
        for idx in range(15):
            out[idx] += coeff * role_coefficients[name][idx]
    return out


assert row16 == linear_combination(
    {"a": 1, "c": 3, "e": 1, "g": 2, "H": 2, "B": 1,
     "F": 2, "I": 1, "C": 1, "D": 1}
)
assert row17 == linear_combination(
    {"a": 1, "c": 1, "e": 1, "g": 1, "H": 1, "B": 1,
     "F": 1, "I": 1, "C": 1, "D": 1, "P": 1}
)
assert row15 == [0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 3, 0, 0, 0, 0]

# ---------- local algebra checked symbolically and over regular pairs ----------
a, c, e, g, H, B, F, I, C, D, P = sp.symbols("a c e g H B F I C D P")
local_rows = [H + D, B + C, F + C + D, B + F + 2 * a + P,
              F + H + I + 2 * c, e + I + P, a + c + e + 3 * g]
local_weights = (2, 2, 1, 1, 1, 2, 1)
L16 = a + 3 * c + e + 2 * g + 2 * H + B + 2 * F + I + C + D
L17 = a + c + e + g + H + B + F + I + C + D + P
assert sp.expand(sum(w * r for w, r in zip(local_weights, local_rows))
                 - 3 * L17) == 0
assert sum(w * cap for w, cap in zip(local_weights, (1, 1, 1, 9, 9, 9, 36))) == 77
assert sp.expand(
    L16 - ((a + c + e + 2 * g) + (B + C) + (F + C + D)
           + (F + H + I + 2 * c) + H - C)
) == 0

regular_count = 0
for Hv in (0, 1):
    for Cv in (0, 1):
        Bv = 1 - Cv
        for Dv in (0, 1):
            Fv = 1 - Cv - Dv
            if Fv < 0 or Hv + Dv > 1:
                continue
            for cv in range(5):
                Iv = 9 - Fv - Hv - 2 * cv
                if Iv < 0:
                    continue
                for av in range(5):
                    for Pv in range(10):
                        if Bv + Fv + 2 * av + Pv > 9:
                            continue
                        for ev in range(10):
                            if ev + Iv + Pv > 9:
                                continue
                            for gv in range(13):
                                if av + cv + ev + 3 * gv > 36:
                                    continue
                                values = dict(
                                    a=av, c=cv, e=ev, g=gv, H=Hv, B=Bv,
                                    F=Fv, I=Iv, C=Cv, D=Dv, P=Pv,
                                )
                                if (int(L16.subs(values)) == 40
                                        and int(L17.subs(values)) == 25):
                                    regular_count += 1
                                    assert av <= 4
                                    assert cv + gv + Cv + Fv == 11 + Pv
                                    assert av + cv + ev + 3 * gv + Cv + Fv == 36 + Pv
assert regular_count == 9

# ---------- weighted certificate for M <= 1770 and exact 1770 enumeration ----------
v = [1680, 300, 840, 0, 634, 94, 0, 576, 116, 288, 240, 334, 0, 0,
     252, 60, 97, 109]
assert list(sp.Matrix(v).T * sp.Matrix(rows)) == [1680, 1980] + [1680] * 13
assert sp.Matrix(v).dot(sp.Matrix(bounds)) == 2973960
assert 2973960 == 1680 * 1770 + 360
assert 1680 * 1771 > 2973960

positive_rows = [j for j, weight in enumerate(v) if weight]
assert len(positive_rows) == 14
costs = [v[j] for j in positive_rows] + [300]
system = sp.Matrix([rows[j] for j in positive_rows]
                   + [list(sp.eye(15).row(1))])
assert system.det() == 3360
inverse = system.inv()


def allocations(total, cost_list):
    if len(cost_list) == 1:
        if total % cost_list[0] == 0:
            yield [total // cost_list[0]]
        return
    first = cost_list[0]
    for amount in range(total // first + 1):
        for rest in allocations(total - amount * first, cost_list[1:]):
            yield [amount] + rest


found = {}
for vector in allocations(2973960 - 1680 * 1770, costs):
    slacks_positive = vector[:-1]
    x1_value = vector[-1]
    rhs = [bounds[j] - s for s, j in zip(slacks_positive, positive_rows)]
    rhs.append(x1_value)
    point = inverse * sp.Matrix(rhs)
    if any(value.q != 1 or value < 0 for value in point):
        continue
    slack = sp.Matrix(bounds) - sp.Matrix(rows) * point
    if any(s < 0 for s in slack):
        continue
    assert sum(point) == 1770
    E = point[1] + slack[1] + slack[2] + slack[5] + slack[16] + slack[17]
    assert point[2] > 10 * E
    key = tuple(int(value) for value in point)
    assert key not in found
    found[key] = int(E)

expected_profiles = {
    (10, 1, 31, 39, 31, 48, 131, 24, 24, 423, 189, 141, 378, 273, 27): 1,
    (11, 0, 24, 43, 24, 62, 126, 31, 31, 402, 196, 134, 392, 266, 28): 0,
    (11, 0, 30, 40, 30, 50, 130, 25, 25, 420, 190, 140, 380, 272, 27): 0,
    (11, 0, 32, 39, 31, 47, 131, 24, 24, 423, 189, 141, 378, 273, 27): 3,
    (11, 0, 31, 39, 31, 48, 131, 24, 24, 423, 189, 141, 378, 273, 27): 1,
}
assert found == expected_profiles and len(found) == 5
for profile, E_value in sorted(found.items()):
    print("1770 profile:", list(profile), "E =", E_value,
          "x2 =", profile[2], "10E =", 10 * E_value)
print("1770 enumeration: 5 profiles, all violate x2 <= 10E")

# ---------- lower bound: checksum residue-zero code on Z/11 ----------
def compositions(total, length):
    if length == 1:
        yield (total,)
        return
    for first in range(total + 1):
        for rest in compositions(total - first, length - 1):
            yield (first,) + rest


assert comb(17, 7) == 19448 and 19448 // 11 == 1768
words = [
    word for word in compositions(7, 11)
    if sum(i * word[i] for i in range(11)) % 11 == 0
]
assert len(words) == 1768 and len(set(words)) == 1768
shadows = set()
for word in words:
    for i in range(11):
        if word[i] > 0:
            shadow = list(word)
            shadow[i] -= 1
            assert tuple(shadow) not in shadows
            shadows.add(tuple(shadow))
all_shadows = set(compositions(6, 11))
assert len(all_shadows) == comb(16, 6) == 8008
assert shadows == all_shadows and len(shadows) == 8008
print("lower bound: 1768 codewords with 8008 distinct shadows")

print("ALL PYTHON CHECKS PASSED")
