# c2-2e3-1769: $C_2(2^3,1^5)$-invariant $M(11,7)\neq 1{,}769$ elimination

**Result.** NO $C_2(2^3,1^5)$-invariant single-deletion multiset code on 11 symbols of degree 7 has size $1{,}769$; equivalently, no single-deletion multiset code of size $1{,}769$ is invariant under any permutation of cycle type $2^3 1^5$ in $S_{11}$.

**Combined headline.** Together with sibling `../c3-1769/` (cycle type $3^3 1^2$), `../c3-32-1769/` (cycle type $3^2 1^5$), `../aut-obstructions/` (cycle type $3^1 1^8$, all odd prime orders $p\in\{5,7,11\}$, and transpositions $C_2(2,1^9)$), and `../c2-2e2-1769/` (cycle type $2^2 1^7$), this eliminates `10 / 12` prime-order cycle types in $S_{11}$ at size $1{,}769$. Only TWO prime-order cycle types remain open: `2^4 1^3` and `2^5 1`, plus the general non-symmetric $M(11,7)=1{,}769$ question. No priority or novelty claim is made.

**What is here.**
- `PROOF.md` — theorem, exact scope, method, and verification chain.
- `verify.py` — stdlib-only Python replay (no pickles, no external packages, no absolute paths): rebuilds raw multisets $W_7/W_6/W_5$ (`19,448 / 8,008 / 3,003`), derives all 18 global rows/caps directly from raw multisets (rows 15–17 inline, not hardcoded), and derives all `4,398` size-1,769 profiles via exact rational Gauss–Jordan (`7,765` slack allocations); rebuilds all $C_2(2^3,1^5)$ orbits (`968` fixed words, `7,680` admissible free 2-orbits, `1,560` colliding, `520` fixed shadows, `3,744` free shadow orbits, `0` free-to-fixed-shadow collisions); rebuilds `strong_group4398.cnf` (`171,273` vars, `1,477,769` clauses, `25,990,353` bytes) byte-for-byte and asserts its exact SHA-256 `b4e81a48b9e3dbe88a1ff16a28e1c1c14498b5a40f800a7ffc0907676d53cfdb`; runs a dense planted positive control (`1,169` words, `5,093` pairwise-disjoint raw shadows, `15/15` partition types) and five corrupted negative controls (`drop_fixed`, `drop_free`, `add_conflict_fixed`, `add_conflict_free`, `perturb_profile`) via direct assignment satisfaction and unit propagation; decompresses `certs/pass2_trimmed.drat.xz` and verifies it against `strong_group4398.cnf` with freshly compiled `mini_drat` (`rat == 0`).
- `mini_drat.c` — portable C RUP/RAT DRAT verifier (forward checker), compiled on the fly with `cc -O3 -std=c99`.
- `certs/pass2_trimmed.drat.xz` — `12,157,808` bytes (`11.59 MiB`), SHA-256 `32d6a4909318cc5bb906f0bef78d144555e218907977d09679787b2351602a51`, containing the single second-pass trimmed pure-RUP DRAT proof `pass2_trimmed.drat` (`111,868,762` bytes, `1,397,940` lines, SHA-256 `4b211cf52535ea80d833b0fcfa94862797b8ffb29fc5527f36770a5fc3efda64`; `mini_drat` reports `steps=1397940 rup=625628 rat=0 del=772312`).
- `replay.sh` — checks `SHA256SUMS`, compiles `mini_drat.c`, runs `verify.py`, prints `REPLAY PASS`.
- `SHA256SUMS` — manifest verified at the start of replay.

**Reproduction.** Requires Python 3 (standard library only) and a C compiler (`cc`). From this directory:
```sh
bash replay.sh
```
Expected final line: `REPLAY PASS`. Runtime is roughly 75–90 seconds on a laptop. No precompiled binaries, no pickle files, and no hardcoded absolute paths are shipped.
