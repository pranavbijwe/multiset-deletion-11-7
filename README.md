# Single-deletion codes for multisets of size seven

**Pranav Bijwe · 21 December 2026**

How many multisets can we choose if deleting one element must leave enough information to identify the original multiset? Write $M(q,7)$ for this maximum over an alphabet of size $q$. Two different words must have disjoint sets of six-element deletion outcomes. Equivalently, the forbidden change transfers **one** copy of a symbol to another symbol.

| Alphabet | Bounds established here | Proof |
|---|---:|---|
| Eleven symbols (general) | $1768 \le M(11,7) \le 1769$ | [Upper bound](eleven/PROOF.md) · [Lower witness](PROVENANCE.md) |
| Eleven symbols ($C_3(3^3,1^2)$-invariant) | $M_{C_3(3^3,1^2)}(11,7) \le 1768$ (no size-$1{,}769$ code) | [DRAT + Lean elimination](c3-1769/PROOF.md) |
| Eleven symbols (prime $p \ge 5$, $C_3(3^1,1^8)$, transpositions $C_2(2,1^9)$) | $p \nmid |\mathrm{Aut}(C)|$ for $p \ge 5$ ($|\mathrm{Aut}(C)|=2^a 3^b$); $C_5(5,1^6) \le 1750$, $C_3(3^1,1^8) \le 1760$, $C_2(2,1^9) \le 1766$ | [DRAT + Lean obstructions](aut-obstructions/PROOF.md) |
| Ten symbols | $M(10,7) \le 1161$ | [Parity argument](ten/PROOF.md) |

For eleven symbols, the known cyclic checksum construction $W_{1768}$ covers all 8,008 deletion outcomes exactly once (with $\mathrm{Aut}(W_{1768}) \cong C_{10}$; it is invariant under $C_5(5^2,1)$ and $C_2(2^5,1)$, and is **not** $C_3$-invariant). A larger code could use words with fewer distinct symbols and hence fewer outcomes per word. **Whether 1,769 words are attainable in general remains open here** (as do $C_3(3^2,1^5)$ and the non-transposition involutions $C_2(2^2,1^7), C_2(2^3,1^5), C_2(2^4,1^3), C_2(2^5,1)$, and whether a $C_3(3^3,1^2)$-invariant code of size $1{,}768$ exists). We provide no construction of size 1,769.

## How the upper bounds work

On eleven symbols, we count words according to the multiplicities of their symbols. Constraints for an ordered pair of marked symbols leave only five possible count vectors at size 1,770. Counting exceptions for each first symbol rules out all five. This improves the [earlier upper bound of 1,772](EARLIER.md) in this repository.

For $C_3(3^3,1^2)$-invariant codes at size 1,769 (`c3-1769/`), exact orbit and marked-pair reductions shrink the $4{,}398$ row-feasible global profiles to $8$, then $6$ profiles with $11{,}520$ fixed-word selections partitioned into $1{,}072$ normalizer orbits; every orbit is refuted by a pure-RUP DRAT proof ($1{,}089{,}196$ RUP steps, $0$ RAT steps) independently replayed from raw multisets alongside Lean 4.37.0 arithmetic/symmetry checks.

For broader automorphism obstructions at size 1,769 (`aut-obstructions/`), exact orbit modular arithmetic eliminates $C_{11}(11)$ and $C_5(5^2,1)$; exact self-collision plus type-$(1^7)$ independence bounds paired with a Lean-checked integer dual ($118|C| + 28x_1 \le 97x_{14} + 206{,}294$) yield $|C| \le 1{,}750$ for $C_5(5,1^6)$, $|C| \le 1{,}760$ for $C_3(3^1,1^8)$, and $|C| \le 1{,}766$ for all single transpositions $C_2(2,1^9)$; and for $C_7(7,1^4)$ all $4{,}398$ row-feasible profiles split into $3{,}904$ trivially mod-7 infeasible and $494$ fixed-selection CNFs all refuted by trimmed pure-RUP DRAT proofs (`0` RAT). Together these prove that no prime $p \ge 5$ divides $|\mathrm{Aut}(C)|$ for any size-1,769 code.

On ten symbols, we count the deletion outcomes involving one marked symbol modulo two. The resulting parity condition forces enough unused capacity to exclude size 1,162.

## Reproduction

Use Python 3 (with SymPy 1.14.0 for `eleven/` and `ten/`, standard library only plus a C compiler `cc` for `c3-1769/` and `aut-obstructions/`) and Lean 4.37.0. The root `lean-toolchain` selects the Lean version with elan. A direct Lean binary can also be supplied via `LEAN`. Run these commands from the repository root.

```sh
bash replay.sh
(cd eleven && bash replay.sh)
(cd ten && bash replay.sh)
(cd c3-1769 && bash replay.sh)
(cd aut-obstructions && bash replay.sh)
```

The first command checks the file manifest, regenerates the lower witness, tests its deletion outcomes and replays the earlier 1,772 bound. The next four commands check the general upper bounds, the $C_3(3^3,1^2)$ elimination, and the prime $p \ge 5$, $C_3(3^1,1^8)$, and transposition automorphism obstructions at size 1,769. Python and compiled C (`mini_drat.c`) perform exact finite calculations and DRAT proof replay. Lean checks selected integer and symmetry implications given the counting hypotheses. The derivation of those hypotheses is written mathematics. None of the upper bounds depend on floating-point solver verdicts.

## Context and attribution

The [earlier proof and references](EARLIER.md) give the fractional-cover comparison and construction history. [Eventual optimality of cyclic checksums](https://arxiv.org/abs/2607.13733) concerns sufficiently large degrees. This project studies degree seven. These results have not been externally peer reviewed and no claim of priority is made.

Pranav Bijwe directed the work and takes scholarly responsibility. DeepSeek v4.1 Flash workers through OpenCode explored constraints, generated the SAT/DRAT certificates, and prepared verification files. Google Antigravity (Gemini / Neon) orchestrated the research swarm, designed the $C_3(3^3,1^2)$ reduction/packaging workflow, and ran an isolated blind referee audit from raw multisets. Astra coordinated the earlier general-bound updates and formalization during its session. See the [methodology](AI_METHODOLOGY.md) and [MIT license](LICENSE).
