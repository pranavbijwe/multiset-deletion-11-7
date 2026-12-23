# Single-deletion codes for multisets of size seven

**Pranav Bijwe · 23 December 2026**

How many multisets can we choose if deleting one element must leave enough information to identify the original multiset? Write $M(q,7)$ for this maximum over an alphabet of size $q$. Two different words must have disjoint sets of six-element deletion outcomes. Equivalently, the forbidden change transfers **one** copy of a symbol to another symbol.

| Alphabet | Bounds established here | Proof |
|---|---:|---|
| Eleven symbols (general) | $1768 \le M(11,7) \le 1769$ | [Upper bound](eleven/PROOF.md) · [Lower witness](PROVENANCE.md) |
| Eleven symbols (11 of 12 prime-order cycle types at $1{,}769$) | **$|\mathrm{Aut}(C)| = 2^a$** (no odd prime $p \in \{3,5,7,11\}$ divides $|\mathrm{Aut}(C)|$); no $C_2(2,1^9)$ ($\le 1766$), no $C_2(2^2,1^7)$, no $C_2(2^3,1^5)$, **no $C_2(2^4,1^3)$**; $C_5(5,1^6) \le 1750$; $C_3(3^1,1^8) \le 1760$ | [$C_3(3^3,1^2)$](c3-1769/PROOF.md) · [$C_3(3^2,1^5)$](c3-32-1769/PROOF.md) · [$p \ge 5, C_3(3^1,1^8), C_2(2,1^9)$](aut-obstructions/PROOF.md) · [$C_2(2^2,1^7)$](c2-2e2-1769/PROOF.md) · [$C_2(2^3,1^5)$](c2-2e3-1769/PROOF.md) · [$C_2(2^4,1^3)$](c2-2e4-1769/PROOF.md) |
| Ten symbols | $M(10,7) \le 1161$ | [Parity argument](ten/PROOF.md) |

For eleven symbols, the known cyclic checksum construction $W_{1768}$ covers all 8,008 deletion outcomes exactly once (with $\mathrm{Aut}(W_{1768}) \cong C_{10}$; it is invariant under $C_5(5^2,1)$ and $C_2(2^5,1)$, and is **not** $C_3$-invariant). A larger code could use words with fewer distinct symbols and hence fewer outcomes per word. **Whether 1,769 words are attainable in general remains open here** (any hypothetical size-$1{,}769$ code must have a 2-group automorphism group $|\mathrm{Aut}(C)| = 2^a$ containing no $2\,1^9$, $2^2\,1^7$, $2^3\,1^5$, or $2^4\,1^3$ involution; **only one prime-order cycle type $C_2(2^5,1)$** and trivial-automorphism codes remain open in all of $S_{11}$). We provide no construction of size 1,769.

## How the upper bounds work

On eleven symbols, we count words according to the multiplicities of their symbols. Constraints for an ordered pair of marked symbols leave only five possible count vectors at size 1,770. Counting exceptions for each first symbol rules out all five. This improves the [earlier upper bound of 1,772](EARLIER.md) in this repository.

For symmetry obstructions at size 1,769, six independent self-contained directories eliminate **11 of the 12 prime-order cycle types in $S_{11}$** (all odd-prime types $11$, $7\,1^4$, $5^2\,1$, $5\,1^6$, $3^3\,1^2$, $3^2\,1^5$, $3^1\,1^8$ plus involutions $2\,1^9$, $2^2\,1^7$, $2^3\,1^5$, $2^4\,1^3$), proving $|\mathrm{Aut}(C)| = 2^a$ with no $2\,1^9$, $2^2\,1^7$, $2^3\,1^5$, or $2^4\,1^3$ involutions:
- `c3-1769/` ($C_3(3^3,1^2)$): exact orbit and marked-pair reductions shrink the $4{,}398$ row-feasible global profiles to $6$ profiles with $1{,}072$ normalizer orbits, each refuted by a pure-RUP DRAT proof ($1{,}089{,}196$ RUP steps, $0$ RAT) plus Lean 4.37.0 checks.
- `c3-32-1769/` ($C_3(3^2,1^5)$): a single grouped parametric CNF over all $4{,}398$ row-feasible profiles with exact profile selectors is refuted by one trimmed pure-RUP DRAT proof ($404\text{ KB}$ compressed, $35{,}592$ RUP lemmas, $0$ RAT, ~7s replay).
- `aut-obstructions/` ($p \ge 5$, $C_3(3^1,1^8)$, $C_2(2,1^9)$): exact modular arithmetic eliminates $C_{11}(11)$ and $C_5(5^2,1)$; self-collision and type-$(1^7)$ independence bounds paired with a Lean 4.37.0 integer dual ($118|C| + 28x_1 \le 97x_{14} + 206{,}294$) yield $|C| \le 1{,}750$ for $C_5(5,1^6)$, $|C| \le 1{,}760$ for $C_3(3^1,1^8)$, and $|C| \le 1{,}766$ for $C_2(2,1^9)$; and for $C_7(7,1^4)$ all $4{,}398$ profiles split into $3{,}904$ mod-7 infeasible and $494$ fixed-selection CNFs all refuted by trimmed pure-RUP DRAT proofs (`0` RAT).
- `c2-2e2-1769/` ($C_2(2^2,1^7)$): a weighted type-$(1^7)$ independence bound ($x_{14} \le 26$) eliminates $4{,}346$ of the $4{,}398$ row-feasible profiles, and all $52$ remaining $x_{14}=26$ profiles are refuted by `full_hole2` pure-RUP DRAT proofs ($53$ trimmed proofs totaling $18.5\text{ KiB}$ compressed, $3{,}483$ RUP steps, $0$ RAT).
- `c2-2e3-1769/` ($C_2(2^3,1^5)$): a single grouped parametric sequential-counter CNF over all $4{,}398$ row-feasible profiles (`171,273` vars, `1,477,769` clauses) is refuted by one trimmed pure-RUP DRAT proof ($11.59\text{ MiB}$ compressed, $625{,}628$ RUP lemmas, $0$ RAT, ~69s replay).
- `c2-2e4-1769/` ($C_2(2^4,1^3)$): exact fixed-word projection partitions all $4{,}398$ profiles into $2{,}392$ fixed-infeasible (refuted by one pure-RUP DRAT, $131\text{ KiB}$ compressed) and $2{,}006$ fixed-feasible profiles (refuted by one grouped marked-pair shadow-slack relaxation CNF, $24{,}670$ vars, $254{,}542$ clauses, one trimmed pure-RUP DRAT of $2.27\text{ MiB}$ compressed, $85{,}376$ RUP lemmas, $0$ RAT, ~22s replay), backed by Lean 4.37.0 (`VerifyIneqs.lean`) and dense planted positive + 8 negative controls.

On ten symbols, we count the deletion outcomes involving one marked symbol modulo two. The resulting parity condition forces enough unused capacity to exclude size 1,162.

## Reproduction

Use Python 3 (with SymPy 1.14.0 for `eleven/` and `ten/`, standard library only plus a C compiler `cc` for `c3-1769/`, `c3-32-1769/`, `aut-obstructions/`, `c2-2e2-1769/`, `c2-2e3-1769/`, and `c2-2e4-1769/`) and Lean 4.37.0. The root `lean-toolchain` selects the Lean version with elan. A direct Lean binary can also be supplied via `LEAN`. Run these commands from the repository root.

```sh
bash replay.sh
(cd eleven && bash replay.sh)
(cd ten && bash replay.sh)
(cd c3-1769 && bash replay.sh)
(cd c3-32-1769 && bash replay.sh)
(cd aut-obstructions && bash replay.sh)
(cd c2-2e2-1769 && bash replay.sh)
(cd c2-2e3-1769 && bash replay.sh)
(cd c2-2e4-1769 && bash replay.sh)
```

The first command checks the file manifest, regenerates the lower witness, tests its deletion outcomes and replays the earlier 1,772 bound. The next eight commands check the general upper bounds and all 11 eliminated prime-order automorphism classes at size 1,769. Python and compiled C (`mini_drat.c`) perform exact finite calculations and DRAT proof replay. Lean checks selected integer and symmetry implications given the counting hypotheses. The derivation of those hypotheses is written mathematics. None of the upper bounds depend on floating-point solver verdicts.

## Context and attribution

The [earlier proof and references](EARLIER.md) give the fractional-cover comparison and construction history. [Eventual optimality of cyclic checksums](https://arxiv.org/abs/2607.13733) concerns sufficiently large degrees. This project studies degree seven. These results have not been externally peer reviewed and no claim of priority is made.

Pranav Bijwe directed the work and takes scholarly responsibility. DeepSeek v4.1 Flash workers through OpenCode explored constraints, generated the SAT/DRAT certificates, and prepared verification files. Google Antigravity (Gemini / Neon) orchestrated the research swarm, designed the $C_3(3^3,1^2)$ reduction/packaging workflow, and ran an isolated blind referee audit from raw multisets. Astra coordinated the earlier general-bound updates and formalization during its session. See the [methodology](AI_METHODOLOGY.md) and [MIT license](LICENSE).
