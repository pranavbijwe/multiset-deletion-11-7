#!/usr/bin/env python3
"""Negative checks for Verify.py: corrupt certificates must be rejected."""

assert __debug__, "Run Python without -O: this script relies on assertions."

from copy import deepcopy
import Verify


def expect_failure(label, fn):
    try:
        fn()
    except AssertionError:
        print(f"PASS negative: {label}")
        return
    raise AssertionError(f"negative check unexpectedly passed: {label}")


def main():
    # 1. Wrong local capacity (9 -> 10) must fail.
    bad_rows = deepcopy(Verify.LOCAL_ROWS)
    q, r, expr, slack, cap = bad_rows[0]
    bad_rows[0] = (q, r, expr, slack, cap + 1)
    expect_failure("local capacity 9 -> 10",
                   lambda: Verify.check_capacity_table(bad_rows))

    # 2. Wrong local role coefficient (2b -> b) must fail.
    bad_rows = deepcopy(Verify.LOCAL_ROWS)
    q, r, expr, slack, cap = bad_rows[1]
    expr["b"] = 1
    bad_rows[1] = (q, r, expr, slack, cap)
    expect_failure("local role coefficient 2b -> b",
                   lambda: Verify.check_local_rows(bad_rows))

    # 3. Wrong local parity algebra: remove a slack row or change capacity.
    bad_rows = deepcopy(Verify.LOCAL_ROWS)
    q, r, expr, slack, cap = bad_rows[0]
    bad_rows[0] = (q, r, expr, slack, cap + 1)
    expect_failure("local parity capacity sum 189 -> 190",
                   lambda: Verify.check_local_parity_algebra(bad_rows))

    # 4. Wrong shadow weight (6: 30 -> 31) must fail per-word identity.
    bad_weights = dict(Verify.WEIGHTS)
    bad_weights["6"] = 31
    expect_failure("word weight 6: 30 -> 31",
                   lambda: Verify.check_word_weight_identity(weights=bad_weights))

    # 5. Wrong excess (61: 12 -> 11) must fail per-word identity.
    bad_excess = dict(Verify.EXCESS)
    bad_excess["61"] = 11
    expect_failure("excess 61: 12 -> 11",
                   lambda: Verify.check_word_weight_identity(excess=bad_excess))

    # 6. Wrong weighted capacity total via shadow weight must fail.
    expect_failure("weighted total with shadow weight altered",
                   lambda: Verify.check_weighted_total(weights=bad_weights))

    # 7. Wrong triple cap (13 -> 14) must fail weighted total and triple bound.
    expect_failure("triple cap 13 -> 14",
                   lambda: Verify.check_weighted_total(triple_cap=14))

    # 8. Wrong global row weight must fail global algebra.
    bad_gweights = dict(Verify.GLOBAL_WEIGHTS)
    bad_gweights["a"] = 31
    expect_failure("global row weight a: 30 -> 31",
                   lambda: Verify.check_global_algebra(weights=bad_gweights))

    # 9. Wrong global row capacity must fail global algebra.
    bad_grows = deepcopy(Verify.GLOBAL_ROWS)
    lhs, rhs, wt = bad_grows["a"]
    bad_grows["a"] = (lhs, rhs + 1, wt)
    expect_failure("global row a capacity 10 -> 11",
                   lambda: Verify.check_global_algebra(global_rows=bad_grows))

    # 10. Wrong global coefficient in a shadow row must fail global algebra.
    bad_grows = deepcopy(Verify.GLOBAL_ROWS)
    lhs, rhs, wt = bad_grows["d"]
    lhs["x4111"] = 2
    bad_grows["d"] = (lhs, rhs, wt)
    expect_failure("global row d coefficient 3*x4111 -> 2*x4111",
                   lambda: Verify.check_global_algebra(global_rows=bad_grows))

    # 11. Wrong final arithmetic must fail (total 34890 -> 34861).
    expect_failure("final total 34890 -> 34861",
                   lambda: Verify.check_final_arithmetic(total=34861))

    # 12. Claiming a stronger bound 1160 from the same constant must fail.
    expect_failure("bound 1161 -> 1160 check",
                   lambda: Verify.check_final_arithmetic(bound=1160))

    print("PASS: all 12 negative checks rejected corrupted certificates.")


if __name__ == "__main__":
    main()
