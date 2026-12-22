# c2-2e2-1769: $C_2(2^2,1^7)$-invariant $M(11,7)\neq 1{,}769$ elimination

**Result.** NO $C_2(2^2,1^7)$-invariant single-deletion multiset code on 11 symbols of degree 7 has size $1{,}769$; equivalently, no single-deletion multiset code of size $1{,}769$ is invariant under any permutation of cycle type $2^2 1^7$ in $S_{11}$.

**Combined headline.** Together with sibling `../c3-1769/` (cycle type $3^3 1^2$), `../c3-32-1769/` (cycle type $3^2 1^5$), and `../aut-obstructions/` (cycle type $3^1 1^8$, all odd prime orders $p\in\{5,7,11\}$, and transpositions $C_2(2,1^9)$), this proves for every single-deletion multiset code $C\subseteq W_7$ on 11 symbols of size $|C|=1{,}769$:
- **no odd prime divides $|\mathrm{Aut}(C)|$**, so $|\mathrm{Aut}(C)|=2^a$ is a 2-group;
- **no transposition lies in $\mathrm{Aut}(C)$**;
- **no automorphism of cycle type $2^2 1^7$ lies in $\mathrm{Aut}(C)$**.

**Open.** Only three involution cycle types remain open in all of $S_{11}$ at size $1{,}769$: $2^3 1^5$, $2^4 1^3$, $2^5 1$ (plus trivial/non-symmetric automorphism groups and the general non-symmetric existence/nonexistence of $M(11,7)=1{,}769$). No priority or novelty claim is made.

**What is here.**
- `PROOF.md` — theorem, exact scope, method, combined consequence, and verification chain.
- `verify.py` — stdlib-only Python replay (no pickles, no external packages, no absolute paths): rebuilds raw multisets $W_7/W_6/W_5$ (`19,448 / 8,008 / 3,003`), the 18 global rows/caps, and all `4,398` size-1,769 profiles via exact rational Gauss–Jordan (`4,346` with $x_{14}\ge27$ + `52` with $x_{14}=26$); rebuilds all $C_2(2^2,1^7)$ orbits (`2,920` fixed words, `5,400` admissible free 2-orbits, `2,864` colliding, `1,432` fixed shadows, `3,288` free shadow orbits, `0` free-to-fixed-shadow collisions); rebuilds `x14_le26.cnf` and all `52 / 52` `profile_*.cnf` byte-for-byte in a temp directory and checks every SHA-256 against `certs/manifest.json`; extracts all `53 / 53` trimmed proofs from the archive, checks every proof SHA-256, and verifies all 53 with freshly compiled `mini_drat` (`rat=0` on all 53); and runs a dense planted positive control (`456` words, `1,511` pairwise-disjoint raw shadows) plus corrupted negative controls on BOTH the `x14_le26` weighted-IS encoder and the `full_hole2` profile encoder.
- `mini_drat.c` — portable C RUP/RAT DRAT verifier (forward checker), compiled on the fly with `cc -O3 -std=c99`.
- `certs/trimmed_c2_2e2_drat.tar.xz` — `18,948` bytes (`18.5 KiB`), SHA-256 `2b117aa7d1f7bf9eeb127ded30761d1c97c335387898b0b576a46ecea0b40c39`, containing all `53` trimmed pure-RUP DRAT proofs (`x14_le26` + 52 `x14=26` profiles, `3,483` RUP steps total, `0` RAT steps).
- `certs/manifest.json` — exact per-file CNF SHA-256s, trimmed proof SHA-256s, variable/clause counts, profiles, and totals.
- `replay.sh` — checks `SHA256SUMS`, compiles `mini_drat.c`, runs `verify.py`, prints `REPLAY PASS`.
- `SHA256SUMS` — manifest verified at the start of replay.

**Reproduction.** Requires Python 3 (standard library only) and a C compiler (`cc`). From this directory:
```sh
bash replay.sh
```
Expected final line: `REPLAY PASS`. Runtime is roughly 45–60 seconds on a laptop. No precompiled binaries, no pickle files, and no hardcoded absolute paths are shipped.
