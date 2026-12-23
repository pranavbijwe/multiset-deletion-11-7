# c2-2e4-1769: $C_2(2^4,1^3)$-invariant $M(11,7)\neq 1{,}769$ elimination

**Result.** NO $C_2(2^4,1^3)$-invariant single-deletion multiset code on 11 symbols of degree 7 has size $1{,}769$; equivalently, no single-deletion multiset code of size $1{,}769$ is invariant under any permutation of cycle type $2^4 1^3$ in $S_{11}$.

**Combined headline.** Together with sibling releases `../c3-1769/`, `../c3-32-1769/`, `../aut-obstructions/`, `../c2-2e2-1769/`, and `../c2-2e3-1769/`, this eliminates `11 / 12` prime-order cycle types in $S_{11}$ at size $1{,}769$ (`11^1`, `7^1 1^4`, `5^2 1`, `5^1 1^6`, `3^3 1^2`, `3^2 1^5`, `3^1 1^8`, `2^1 1^9`, `2^2 1^7`, `2^3 1^5`, `2^4 1^3`). Only ONE prime-order cycle type remains open: `2^5 1`, plus general non-symmetric automorphism groups and the general $M(11,7)=1{,}769$ question. No priority or novelty claim is made.

**What is here.**
- `PROOF.md` — theorem, exact scope, method, and verification chain.
- `STATEMENT_CHECK.md` — exact claim boundaries and what is NOT claimed.
- `VERIFICATION.md` — what `replay.sh` checks and expected output.
- `verify.py` — stdlib-only Python replay (ZERO pickles, ZERO third-party imports, no absolute paths): rebuilds raw multisets $W_7/W_6/W_5$ (`19,448 / 8,008 / 3,003`), derives all 18 global rows/caps inline and all `4,398` size-1,769 profiles via exact rational Gauss–Jordan (`7,765` slack allocations); rebuilds all $C_2(2^4,1^3)$ orbits (`280` fixed words, `8,912` admissible free 2-orbits, `672` colliding; `168` fixed / `3,920` free shadow orbits; zero free-to-fixed-shadow collisions); independently audits every soundness invariant of `fixedpair_relax` (11 pairwise-disjoint roles, 7 exact `INEQS` shadow-class capacities, 110 ordered-pair identities, `389,780` local integer states with nonnegative slacks, outside-pair evenness, fixed-pair role checks, exhaustive gadget audit); independently classifies all `4,398` profiles via exact matching over 35 conflict components (`2,392` fixed-infeasible + `2,006` fixed-feasible, zero gaps); rebuilds BOTH CNFs byte-for-byte and asserts their exact SHA-256 hashes; runs a dense planted positive control (`1,384` words, `5,990` pairwise-disjoint shadows, 100% of all shared clauses of both CNFs satisfied) and 8 corrupted negative controls (all immediate UP conflicts); decompresses both `.drat.xz` certificates and verifies them with freshly compiled `mini_drat` (`rat == 0`; optional `drat-trim -U` if on PATH).
- `certs/fixed_infeas_2392_kis.core.drat.xz` — `134,280` bytes, SHA-256 `c8f2629c7a2eac094256a2904b37b1399ddd8aaf099da40cab435b5b331c5452`; decompresses to `1,566,385` bytes, SHA-256 `acbeb8a8502a15cbdd41f69b43dc07d539f3b07e42b2baa7b9567d69a814b655`; `mini_drat`: `steps=37619 rup=4474 rat=0 del=33145`.
- `certs/grouped_all2006.trim.drat.xz` — `2,376,564` bytes, SHA-256 `54266577ff371bdba587b2f09752c38b74f07c4df98eb77acdd3a13a124626e6`; decompresses to `33,777,080` bytes, SHA-256 `91c9eefdbf36f90eaf416306af9e593db0f8ab456eef3f4cb6af85ebaa6daf48`; `mini_drat`: `steps=245412 rup=85376 rat=0 del=160036`.
- `VerifyIneqs.lean` — Lean 4 machine verification (pinned Lean 4.37.0, `0 sorry`, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]`) of all 5 local `SLVEC_EXPR` bounds from the 7 `INEQS`.
- `mini_drat.c` — portable C forward RUP/RAT DRAT verifier, compiled on the fly with `cc -O3 -std=c99`.
- `replay.sh` — checks `SHA256SUMS`, compiles `mini_drat.c`, runs `verify.py`, prints `REPLAY PASS`.

**Reproduction.** Requires Python 3 (standard library only) and a C compiler (`cc`). From this directory:
```sh
bash replay.sh
```
Expected final line: `REPLAY PASS`. Runtime is roughly 30–45 seconds on a laptop. No precompiled binaries, no pickle files, and no hardcoded absolute paths are shipped.

**Authorship & AI disclosure.** Sole human author: **Pranav Bijwe** (MIT License, see `LICENSE`). AI contributions are disclosed honestly: **Gemini 4 Neon** performed the independent zero-trust blind referee audit (`REFEREE_AUDIT_REPORT.md`, `VerifyIneqs.lean`) and **DeepSeek** assisted with packaging and the standalone stdlib-only verifier. All claims are reproducible from the shipped artifacts alone.
