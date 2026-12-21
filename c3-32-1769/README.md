# c3-32-1769: $C_3(3^2,1^5)$-invariant $M(11,7)\neq 1{,}769$ elimination

**Result.** NO $C_3(3^2,1^5)$-invariant single-deletion multiset code on 11 symbols of degree 7 has size $1{,}769$.

**Combined headline.** Together with sibling `../c3-1769/` (cycle type $3^3 1^2$) and `../aut-obstructions/` (cycle type $3^1 1^8$, all odd prime orders $p\in\{5,7,11\}$, and transpositions $C_2(2,1^9)$), this proves that for every single-deletion multiset code $C\subseteq W_7$ on 11 symbols of size $|C|=1{,}769$:
- **no odd prime divides $|\mathrm{Aut}(C)|$**, i.e. $|\mathrm{Aut}(C)|=2^a$ is a 2-group;
- **no transposition lies in $\mathrm{Aut}(C)$**.

**Open.** Non-transposition 2-group involutions ($2^2 1^7$, $2^3 1^5$, $2^4 1^3$, $2^5 1$), trivial automorphism groups, and the general (non-symmetric) existence/nonexistence of $M(11,7)=1{,}769$ remain open; whether a $C_3(3^2,1^5)$-invariant code of size $1{,}768$ exists is not established here. No priority or novelty claim is made.

**What is here.**
- `PROOF.md` — theorem, exact scope, method, combined consequence, and verification chain.
- `verify.py` — stdlib-only Python replay (no pickles, no external packages, no hardcoded absolute paths): rebuilds raw multisets $W_7/W_6/W_5$ (`19,448 / 8,008 / 3,003`), the 18 global rows/caps, all `4,398` size-1,769 profiles via exact rational Gauss–Jordan; rebuilds all $C_3(3^2,1^5)$ orbits (`485` fixed words, `5,443` admissible free orbits, `878` colliding, `283` fixed shadows, `2,575` free shadow orbits, `0` free-to-fixed-shadow collisions); rebuilds `group_4398.cnf` (`119,973` vars, `1,277,987` clauses) byte-for-byte in a temp directory and asserts SHA-256 `1bc0042b4d552810cc8bcba2893eccd1adcdf1e1e5e557715d9762bfa505ef0f`; decompresses and verifies the trimmed DRAT proof with compiled `mini_drat` (`steps=151502`, `rup=35592`, `rat=0`); and runs a dense planted 400-word raw-verified positive control plus 10 profile perturbations and 4 corrupted base assignments using direct unit propagation/assignment satisfaction (no SAT solver).
- `mini_drat.c` — portable C RUP/RAT DRAT verifier (forward checker), compiled on the fly with `cc -O3 -std=c99`.
- `certs/trimmed_group_4398.drat.xz` — trimmed pure-RUP DRAT proof (`413,308` bytes, SHA-256 `2f0560ca6f2a01714b550919aff8590da206f2a31effcfb1bdbdbfbcbbd3c342`), 0 RAT steps.
- `replay.sh` — checks `SHA256SUMS`, compiles `mini_drat.c`, runs `verify.py`, prints `REPLAY PASS`.
- `SHA256SUMS` — manifest verified at the start of replay.

**Reproduction.** Requires Python 3 (standard library only) and a C compiler (`cc`). From this directory:
```sh
bash replay.sh
```
Expected final line: `REPLAY PASS`. Runtime is roughly 8–15 seconds on a laptop. No precompiled binaries, no pickle files, and no hardcoded absolute paths are shipped. Intended as `c3-32-1769/` alongside `../c3-1769/` and `../aut-obstructions/` in `pranavbijwe/multiset-deletion-11-7/`.
