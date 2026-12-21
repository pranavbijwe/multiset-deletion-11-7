# aut-obstructions: audited automorphism obstructions for $M(11,7)=1{,}769$

**Result.** For every size-$1{,}769$ single-deletion multiset code $C$ on 11 symbols of degree 7:

1. **No prime $p \ge 5$ divides $|\mathrm{Aut}(C)|$** (all cycle types $C_{11}(11)$, $C_5(5^2,1)$, $C_5(5,1^6)$, $C_7(7,1^4)$ are eliminated). Hence $|\mathrm{Aut}(C)| = 2^a 3^b$.
2. **No single transposition divides $|\mathrm{Aut}(C)|$**: every $C_2(2,1^9)$-invariant code has size $\le 1{,}766$.
3. Every $C_5(5,1^6)$-invariant code has size $\le 1{,}750$; every $C_3(3^1,1^8)$-invariant code has size $\le 1{,}760$.

**Exact scope / open cases (stated explicitly).**
- **Not claimed here:** $3 \nmid |\mathrm{Aut}(C)|$ or $|\mathrm{Aut}(C)|=2^a$; the cycle type **$C_3(3^2,1^5)$ remains open** (and is not eliminated by this package).
- **Also open:** general non-symmetric $M(11,7)=1{,}769$; and the involutions $C_2(2^2,1^7)$, $C_2(2^3,1^5)$, $C_2(2^4,1^3)$, $C_2(2^5,1)$.
- **$W_{1768}$ note:** the published residue-$0\pmod{11}$ VT code $W_{1768}$ has $\mathrm{Aut}(W_{1768}) \cong C_{10}$ (the ten affine maps $i \mapsto a i \pmod{11}$, fixing symbol $0$). Therefore $W_{1768}$ **is** invariant under $C_5(5^2,1)$ (e.g. $i \mapsto 3i \pmod{11}$, cycle type $5^2 1$) and under $C_2(2^5,1)$ (i.e. $i \mapsto -i \pmod{11}$, cycle type $2^5 1$). This is consistent with the 1769 obstructions: the $C_5(5^2,1)$ obstruction is only at size $\equiv 4 \pmod 5$, while $1768 \equiv 3 \pmod 5$ and all 3 fixed words lie in $W_{1768}$; $C_2(2^5,1)$ is an open case.
- A separate $C_3(3^3,1^2)$ elimination lives in the sibling `c3-1769/` folder (if present); it is **not** used for, and does not imply, any claim in this package.

**What is here.**
- `PROOF.md` — theorem statements, exact scope, proofs and verification chain.
- `AutObstructions.lean` — unified Lean 4.37.0 formal checks (21 `#print axioms` reports, 0 `sorry`, 0 `native_decide`, standard axioms only), combining the audited `AutPrimesAudit.lean` and `C3_31_Elimination.lean`.
- `verify.py` — stdlib-only replay (no pickles, no external packages): rebuilds $W_7/W_6/W_5$ ($19{,}448/8{,}008/3{,}003$), the 18 rows/capacities, the exact integer dual, all $4{,}398$ size-1769 profiles via exact rational Gauss-Jordan, every orbit/fixed-word/self-collision count, the 3904 mod-7 trivial profiles and all 494 nontrivial $C_7$ CNFs, plus the $C_5(5,1^6)$, $C_3(3^1,1^8)$ and $C_2(2,1^9)$ $x_{14}$ CNFs; verifies 100% of DRAT proofs with compiled `mini_drat` (0 RAT), runs planted positive and corrupted negative controls on every encoder, and checks the $W_{1768}$ / $\mathrm{Aut}(W_{1768})\cong C_{10}$ facts.
- `mini_drat.c` — portable C RUP/RAT DRAT verifier, compiled on the fly with `cc -O3`.
- `lean-toolchain` — `leanprover/lean4:v4.37.0`.
- `certs/drat_proofs.tar.xz` — trimmed pure-RUP DRAT proofs (494 $C_7$ proofs + $C_5$ `b4` + $C_3$ `b16` + $C_2$ `b23`), ~1.74 MB compressed.
- `certs/manifest.json` — compact metadata: canonical CNF clause-multiset SHA-256 anchors, proof SHA-256, trimmed proof step counts, and the $C_7$ profile vectors assigned to each proof.
- `SHA256SUMS` — manifest checked at the start of replay.

**Reproduction.** Requires Python 3 (standard library only), a C compiler (`cc`), and Lean 4.37.0. From this directory:
```sh
bash replay.sh
# or, if Lean 4.37.0 is not the default `lean`:
LEAN=/path/to/lean-4.37.0/bin/lean bash replay.sh
```
Expected final line: `REPLAY PASS`. Runtime is roughly 30 seconds. No precompiled binaries, no pickle files, and no hardcoded absolute paths are used. This folder is intended to be added as `aut-obstructions/` inside `multiset-deletion-11-7/`. No priority or novelty claim is made.
