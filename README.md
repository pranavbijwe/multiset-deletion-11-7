# Single-deletion codes for multisets of size seven over eleven symbols

**Pranav Bijwe · 18 December 2026**

How many multisets can we choose if deleting one element must leave enough information to identify the original multiset?

**At most 1,772.** The cyclic checksum construction gives 1,768 codewords. This leaves four possible additional codewords.

The [proof](PROOF.md) counts deletion shadows first for an ordered pair of symbols and then for a single fixed symbol. Rounding at both stages gives an inequality that a fractional count can miss. Combining it with shadow capacities and matching constraints gives

$$
210M+52x_{(6,1)}+8x_{(5,2)}\le372240<210\cdot1773,
$$

where $M$ is the code size and the two $x$ terms count codewords of the indicated multiplicity types. The upper bound requires no search over candidate codes. The exact maximum remains open in this work.

## Contents

| path | role |
|---|---|
| `PROOF.md` | Elementary upper-bound proof and lower-bound statement |
| `verify.py` | Independent stdlib verifier for rows, cuts, and dual certificate; emits `Check.lean` |
| `Check.lean` | Lean 4.37.0 arithmetic replay of the local cuts and final certificate |
| `make_witness.py` | Deterministic generator of the residue-0 1768-word witness |
| `verify_witness.py` | Independent exhaustive shadow verifier for the witness |
| `tests/test_release.py` | Stdlib unit tests, coefficient-order checks, negative controls |
| `replay.sh` | Full non-destructive replay; requires Python 3 and Lean 4.37.0 |
| `lean-toolchain` | Pins Lean to `v4.37.0` for elan users |
| `checksums.sha256` | SHA-256 hashes of packaged files |
| `PROVENANCE.md` | Source and redistribution status of the lower witness |
| `AI_METHODOLOGY.md` | AI assistance, methodology, limitations, acknowledgments |
| `LICENSE` | MIT License |

## Verification

Requirements: Python 3 (standard library only) and Lean 4.37.0. Full success
requires the exact Lean version `4.37.0`. With `elan`, the bundled
`lean-toolchain` selects it; otherwise put a Lean 4.37.0 binary on `PATH` or
set `LEAN=/path/to/lean-4.37.0`.

```sh
shasum -a 256 -c checksums.sha256
python3 verify.py
python3 -m unittest discover -s tests -v
bash replay.sh
```

Expected key output:

```text
UPPER_CERTIFICATE_OK rows=16 types=15 weighted_RHS=372240 210*1773=372330
COEFFICIENTS x0..x14 = 210 262 218 210 210 210 210 210 210 210 210 210 210 210 210
LOCAL_CUTS_OK pairBound=29 symbolBound=102
LOWER_WITNESS_OK words=1768 shadows=8008 sha256=8182a7768ea4f904a82b30414213d30090652e770e15ec922e8ac3c2421b6d45
ALL_REQUESTED_REPLAYS_PASSED
```

`replay.sh` works in a temporary directory for generated files and does not
modify the package. No network access is used. The lower witness is generated
locally and is not stored as third-party data in this package.

## Comparison and references

For comparison, using only the first eleven shadow-capacity rows of the [proof](PROOF.md), the weights
$(840,358,482,222,358,241,174,358,184,144,120)/840$
give each codeword coefficient at least one and total cost $37774/21$. Rounding down gives 1,798. This calculation is a reproducible comparison with a fractional cover, without any claim of priority.

- [Kreindel, Essayag and Zabokritskiy, *Multiset Deletion Codes*](https://arxiv.org/abs/2601.05636) discuss cyclic classes and deletion bounds.
- [Zabokritskiy, *Cyclic Checksums Are Eventually Optimal for Multiset Packings over Prime Alphabets*](https://arxiv.org/abs/2607.13733) proves a result for sufficiently large degrees. The present argument treats the particular degree seven.
- [Witness provenance](PROVENANCE.md) describes the known checksum construction. The included generator builds the family from its definition.

## Methodology, AI disclosure and acknowledgments

Pranav Bijwe directed this research and assumes scholarly responsibility for it. DeepSeek v4.1 Flash workers running through OpenCode explored the constraints and helped build the verification package. Astra coordinated the search, refined the proof and ran independent reviews. Google Antigravity (Gemini/Neon) provided the earlier research infrastructure. See [AI methodology](AI_METHODOLOGY.md).

The counting arguments are written mathematics. Lean checks the integer implications and final arithmetic conditional on the counting rows. Python reconstructs the rows and verifies the lower-bound witness. The result has not undergone external peer review.

## License

[MIT](LICENSE)
