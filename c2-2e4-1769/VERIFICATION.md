# Verification guide — c2-2e4-1769

## One-command replay
```sh
bash replay.sh
```
Requires Python 3 (standard library only) and a C compiler (`cc`). Runtime ~30–45 s on a laptop. Expected final line: `REPLAY PASS`.

`replay.sh` performs:
1. `sha256sum -c SHA256SUMS` (or `shasum -a 256 -c` fallback).
2. Compiles `mini_drat.c` into a temporary directory (`cc -O3 -std=c99`).
3. Runs `python3 verify.py --mini-drat <tmp>/mini_drat`; temp directory is cleaned up.

## What `verify.py` verifies (all rebuilds from raw multisets, no pickles, no third-party imports)
- **Raw + profiles:** $|W_7|,|W_6|,|W_5|=19{,}448,8{,}008,3{,}003$; all 18 rows/caps inline; exact rational Gauss–Jordan → `4,398` profiles (`7,765` slacks).
- **Soundness of `fixedpair_relax`:** 11 disjoint roles; 7 `INEQS` == exact $W_6$ shadow-class capacities; `389,780` INEQS states with nonnegative `SLVEC` slacks (max `35,36,36,40,25`); all 110 ordered-pair identities on all `19,448` words; `6x11` fixed-pair role checks; outside 104 pairs = 52 free orbits with even role counts on all `280` fixed + `8,912` free orbits.
- **Gadget audit:** exhaustive tiny-CNF DPLL tests for `add_many` with duplicate literals, sequential counter `K=0..6`, `enforce_ge_bits` all widths `1 <= wB <= wA <= 4`, weighted sum `3*A+2*B+D`, `cmp_const`/`ge_lit` widths 1..4 and `K in [-2, 2^w+2]`.
- **Orbits:** `280` fixed words, `8,912` admissible free, `672` colliding; `168` fixed / `3,920` free shadows; zero free-to-fixed collisions.
- **Independent classification:** exact matching over 35 conflict components → `2,392` fixed-infeasible + `2,006` fixed-feasible = `4,398` (zero gaps).
- **Byte-for-byte CNF rebuild + SHA-256:**
  - `fixed_infeas_2392.cnf`: 16,998 vars, 148,927 clauses, 2,284,415 bytes, SHA-256 `724353b386f3d0e7989a6f9d017fee5d3d27bd973ce778223809e1c1ab568d38`.
  - `grouped_all2006.cnf`: 24,670 vars, 254,542 clauses, 4,005,623 bytes, SHA-256 `d6c1a51bf50eeb3740524dda9dcea4c924ec94c8a497a48f12caef006cf3128e`.
- **Controls (on CNFs parsed back from disk):** planted $\sigma$-invariant code `1,384` words (`84` fixed + `2*650` free), `5,990` disjoint shadows; Positive A satisfies 100% of `56,912` shared clauses of fixed CNF; Positive B satisfies 100% of `74,158` selector-free clauses of grouped CNF with exact `TB/SB/RB/RPV/BSB/BPV` values; 8 corrupted negatives each hit an immediate UP conflict (shadow collision on both CNFs, wrong fixed parity, `INEQ 4` violation, `INEQ 0` violation, role parity mismatch, `enforce_ge_bits` violation, global `RPV`/`BPV` corruption).
- **Certificates:** checks compressed/decompressed sizes and SHA-256 of both `.drat.xz` files, runs `mini_drat` asserting parseable `MINI_DRAT_VERIFIED` with exact step/rup/del counts and `rat == 0`; if `drat-trim` is on `PATH`, also runs `drat-trim <cnf> <drat> -U` and asserts `s VERIFIED` and `0 RAT lemmas in core`.

## Hashes
| Artifact | Bytes | SHA-256 |
|---|---:|---|
| `certs/fixed_infeas_2392_kis.core.drat.xz` | 134280 | `c8f2629c7a2eac094256a2904b37b1399ddd8aaf099da40cab435b5b331c5452` |
| `fixed_infeas_2392_kis.core.drat` (decompressed) | 1566385 | `acbeb8a8502a15cbdd41f69b43dc07d539f3b07e42b2baa7b9567d69a814b655` |
| `certs/grouped_all2006.trim.drat.xz` | 2376564 | `54266577ff371bdba587b2f09752c38b74f07c4df98eb77acdd3a13a124626e6` |
| `grouped_all2006.trim.drat` (decompressed) | 33777080 | `91c9eefdbf36f90eaf416306af9e593db0f8ab456eef3f4cb6af85ebaa6daf48` |
| `fixed_infeas_2392.cnf` (rebuilt) | 2284415 | `724353b386f3d0e7989a6f9d017fee5d3d27bd973ce778223809e1c1ab568d38` |
| `grouped_all2006.cnf` (rebuilt) | 4005623 | `d6c1a51bf50eeb3740524dda9dcea4c924ec94c8a497a48f12caef006cf3128e` |

## External audits
- Blind Neon Referee audit report: `REFEREE_AUDIT_REPORT.md` (VERDICT: PASS (AIRTIGHT)); Lean proof `VerifyIneqs.lean` compiled with Lean 4.37.0, exit 0, `0 sorry`, `0 native_decide`, axioms `[propext, Classical.choice, Quot.sound]`; both DRATs verified independently with `drat-trim -U` (0 RAT) and `mini_drat` (`rat=0`).
- `verify.py` is a clean standalone rewrite replacing referee test-only `pysat` calls with stdlib pure-Python DPLL/UP and an independent exact matching classifier; no absolute paths, no precompiled binaries, no pickles.

## Expected replay output (key lines)
```
[OK] independent matching classifier: 2392 fixed-infeasible + 2006 fixed-feasible = 4398 (exact partition, zero gaps)
[OK] fixed_infeas_2392.cnf rebuilt byte-for-byte: ...
[OK] grouped_all2006.cnf rebuilt byte-for-byte: ...
[PASS] Positive Control A: planted code satisfies 100% of 56912 shared clauses ...
[PASS] Positive Control B: planted (y,z) satisfies 100% of 74158 selector-free clauses ...
[OK] certs/fixed_infeas_2392_kis.core.drat.xz: ... mini_drat rc=0 rat=0 (steps=37619, rup=4474, del=33145)
[OK] certs/grouped_all2006.trim.drat.xz: ... mini_drat rc=0 rat=0 (steps=245412, rup=85376, del=160036)
ALL C_2(2^4,1^3) CHECKS PASSED in ...
REPLAY PASS
```
