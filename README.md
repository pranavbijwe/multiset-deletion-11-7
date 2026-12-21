# Single-deletion codes for multisets of size seven

**Pranav Bijwe · 21 December 2026**

How many multisets can we choose if deleting one element must leave enough information to identify the original multiset? Write $M(q,7)$ for this maximum over an alphabet of size $q$. Two different words must have disjoint sets of six-element deletion outcomes. Equivalently, the forbidden change transfers **one** copy of a symbol to another symbol.

| Alphabet | Bounds established here | Proof |
|---|---:|---|
| Eleven symbols | $1768 \le M(11,7) \le 1769$ | [Upper bound](eleven/PROOF.md) · [Lower witness](PROVENANCE.md) |
| Ten symbols | $M(10,7) \le 1161$ | [Parity argument](ten/PROOF.md) |

For eleven symbols, the known cyclic checksum construction covers all 8,008 deletion outcomes exactly once. A larger code could use words with fewer distinct symbols and hence fewer outcomes per word. **Whether 1,769 words are attainable remains open here.** We provide no construction of that size.

## How the upper bounds work

On eleven symbols, we count words according to the multiplicities of their symbols. Constraints for an ordered pair of marked symbols leave only five possible count vectors at size 1,770. Counting exceptions for each first symbol rules out all five. This improves the [earlier upper bound of 1,772](EARLIER.md) in this repository.

On ten symbols, we count the deletion outcomes involving one marked symbol modulo two. The resulting parity condition forces enough unused capacity to exclude size 1,162.

## Reproduction

Use Python 3 with SymPy 1.14.0 and Lean 4.37.0. The root `lean-toolchain` selects the Lean version with elan. A direct Lean binary can also be supplied via `LEAN`. Run these commands from the repository root.

```sh
bash replay.sh
(cd eleven && bash replay.sh)
(cd ten && bash replay.sh)
```

The first command checks the file manifest, regenerates the lower witness, tests its deletion outcomes and replays the earlier 1,772 bound. The next two commands check the new upper bounds. Python performs exact finite calculations. Lean checks selected integer implications given the counting hypotheses. The derivation of those hypotheses is written mathematics. Neither upper bound depends on floating-point solver verdicts.

## Context and attribution

The [earlier proof and references](EARLIER.md) give the fractional-cover comparison and construction history. [Eventual optimality of cyclic checksums](https://arxiv.org/abs/2607.13733) concerns sufficiently large degrees. This project studies degree seven. These results have not been externally peer reviewed and no claim of priority is made.

Pranav Bijwe directed the work and takes scholarly responsibility. DeepSeek v4.1 Flash workers through OpenCode explored constraints, checked cases and prepared verification files. Astra coordinated the work and contributed proof refinements and independent verification. Google Antigravity (Gemini/Neon) provided the earlier research infrastructure. See the [methodology](AI_METHODOLOGY.md) and [MIT license](LICENSE).
