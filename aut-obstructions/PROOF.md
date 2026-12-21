# Audited automorphism obstructions for $M(11,7)=1{,}769$

Let $W_7 = \{x\in\mathbb Z_{\ge0}^{11}:\sum_i x_i=7\}$ ($|W_7|=\binom{17}{7}=19{,}448$), $W_6=\{z\in\mathbb Z_{\ge0}^{11}:\sum_i z_i=6\}$ ($|W_6|=\binom{16}{6}=8{,}008$), and $W_5$ ($|W_5|=\binom{15}{5}=3{,}003$). The single-deletion shadow of $x\in W_7$ is $\partial x=\{x-e_i:x_i>0\}\subset W_6$. A **code** is a subset $C\subseteq W_7$ whose members have pairwise disjoint shadows. A code $C$ is $g$-invariant if $\mathrm{Aut}(C)$ contains the permutation $g\in S_{11}$ acting on symbols.

## Proved theorems

**Theorem 1 (odd primes $p\ge 5$).** If $C$ is a size-$1{,}769$ code, then no prime $p\ge 5$ divides $|\mathrm{Aut}(C)|$. Hence $|\mathrm{Aut}(C)|=2^a3^b$.

*Proof.* Since $S_{11}$ has no element of prime order $p>11$, it suffices to eliminate every conjugacy class of prime order $p\in\{5,7,11\}$ in $S_{11}$: $(11)$, $(7,1^4)$, $(5^2,1)$, $(5,1^6)$.

- **$C_{11}(11)$.** A $g$-fixed word has equal multiplicity $c$ on all 11 symbols, requiring $11c=7$, impossible. Thus a $g$-invariant subset has size $11m$, but $1769\equiv 9\pmod{11}$. No profile enumeration is needed.
- **$C_5(5^2,1)$.** A fixed word has constant multiplicities $a,b$ on the two 5-cycles and $c$ on the fixed symbol, $5a+5b+c=7$; exactly 3 solutions: $(0,0,7),(1,0,2),(0,1,2)$. Hence $|C|=f+5m$ with $0\le f\le 3$, whereas $1769\equiv4\pmod5$.
- **$C_5(5,1^6)$.** Every non-constant 5-cycle bitvector $c$ collides with $g(c)$ or $g^2(c)$ in $\mathrm{wt}(c)-1$ coordinates, so every free type-14 5-orbit self-collides ($A_{14}=0$). The 15 fixed type-14 words have $(1,1,1,1,1)$ on $\{0,\dots,4\}$ plus a 2-subset of $\{5,\dots,10\}$; two collide iff the 2-subsets share a vertex. This conflict graph is exactly $L(K_6)$, so $\alpha=3$ and $x_{14}\le 3$. The exact dual inequality (proved below) then gives $118|C|\le 97\cdot3+206{,}294=206{,}585$, i.e. **$|C|\le 1{,}750$**. The $x_{14}\le3$ bound is also certified by a pure-RUP DRAT proof (`b4`, 98 steps).
- **$C_7(7,1^4)$.** Raw orbit decomposition gives 121 fixed words, 2,310 admissible free orbits, 84 fixed shadows and 1,132 free shadow orbits; zero admissible free orbits touch any fixed shadow, and every fixed word covers complete shadow orbits. Exact rational Gauss-Jordan over the 18 global inequalities enumerates all 7,765 slack allocations and yields exactly 4,398 row-feasible size-1769 profiles (all have $x_{14}\in[26,31]$). The mod-7 type/fixed-shadow filter leaves exactly 494 profiles; the other 3,904 produce an empty clause. For each of the 494 survivors, the fixed-profile CNF (121 base variables; pairwise fixed-word conflicts, per-type membership $(x_t-f_t)/7\le A_t$, and fixed-shadow coverage congruence) is rebuilt and refuted by a pure-RUP DRAT proof (0 RAT), verified by the freshly compiled `mini_drat`. Hence no $C_7(7,1^4)$-invariant size-1769 code exists.

Therefore no prime $p\ge5$ divides $|\mathrm{Aut}(C)|$, so only primes 2 and 3 can divide it. $\square$

**Lemma (exact integer dual).** For every code $C$ with profile vector $x=(x_0,\dots,x_{14})$ (indexed by degree-7 types $(7),(6,1),\dots,(1^7)$), the 18 global inequalities $Rx\le\mathrm{caps}$ imply
$$118|C|+28x_1\le 97x_{14}+206{,}294,$$
with the non-negative integer multipliers $y=[118,28,59,0,54,23,0,46,16,23,3,26,0,0,8,25,0,5]$. Consequently $|C|=1769\Rightarrow 97x_{14}\ge2448\Rightarrow x_{14}\ge26$, and:
$x_{14}\le3\Rightarrow|C|\le1750$; $x_{14}\le15\Rightarrow|C|\le1760$; $x_{14}\le22\Rightarrow|C|\le1766$. The identity is checked exactly in `verify.py` and in Lean (`AutPrimesReferee.exact_dual_identity`, `C3_31_Referee.c3_31_dual_identity`).

**Theorem 2 (single transposition $C_2(2,1^9)$).** Every $C_2(2,1^9)$-invariant code has size $\le 1{,}766$; in particular no size-1769 code admits a transposition automorphism.

*Proof.* Every non-fixed type-14 word meets $\{0,1\}$ in one symbol, so it intersects its swap in 6 coordinates; hence $A_{14}=0$. The 162 fixed type-14 words split into two conflict-disjoint blocks: 36 words with $c_0=c_1=0$ forming $L(K_9)$ ($\alpha=4$), and 126 words with $c_0=c_1=1$ representing 5-subsets of the other 9 symbols, i.e. complements of 4-subsets with pairwise intersection $\le2$, with $\alpha=A(9,4,5)=18$. Thus $\alpha=22$; a raw-verified 22-set (4+18 words, 154 disjoint shadows) is exhibited in `verify.py`. The DRAT proof `b23` for the 162-vertex conflict graph with an at-least-23 constraint proves no independent set of size 23 exists, so $x_{14}\le22$, and the dual gives $|C|\le1766$. $\square$

**Theorem 3 ($C_3(3^1,1^8)$).** Every $C_3(3^1,1^8)$-invariant code has size $\le 1{,}760$.

*Proof.* Every non-fixed type-14 word has a non-constant 3-cycle pattern and collides with its image in 6 coordinates, so $A_{14}=0$ (all 84 free type-14 orbits self-collide). The 78 fixed type-14 words split into 8 words disjoint from the 3-cycle forming a clique $K_8$ ($\alpha=1$), and 70 words containing the 3-cycle forming the Johnson graph $J(8,4)$ on the 8 fixed symbols. In $J(8,4)$, disjoint 4-subsets contain disjoint 3-subsets, so $4|S|\le\binom83=56$ and $\alpha=14$. Thus $x_{14}\le15$ (tight: 1 word + 14 affine planes of $\mathbb F_2^3$). The DRAT proof `b16` certifies the 588-edge conflict graph has no independent set of size 16; the dual gives $|C|\le1760$. $\square$

## Exact scope, open cases, and $W_{1768}$

- **Proved:** Theorem 1 ($p\ge5$ excluded, hence $|\mathrm{Aut}(C)|=2^a3^b$), Theorem 2 (no transposition at 1769; size $\le1766$), Theorem 3 ($C_3(3^1,1^8)$ size $\le1760$), and the $C_5(5,1^6)$ size $\le1750$ bound.
- **Open:** general non-symmetric $M(11,7)=1769$; $C_3(3^2,1^5)$; and involutions $C_2(2^2,1^7)$, $C_2(2^3,1^5)$, $C_2(2^4,1^3)$, $C_2(2^5,1)$. Because $C_3(3^2,1^5)$ is open, this package does **not** claim $3\nmid|\mathrm{Aut}(C)|$ or $|\mathrm{Aut}(C)|=2^a$.
- **$W_{1768}$ witness:** $W_{1768}=\{x\in W_7:\sum_i i x_i\equiv0\pmod{11}\}$ has 1,768 words, is 1-perfect (8,008 pairwise disjoint shadows covering all of $W_6$), and has $\mathrm{Aut}(W_{1768})\cong C_{10}$. Indeed, the unique type-$(7)$ word is $(7,0,\dots,0)$ (fixing symbol 0), and the 10 type-$(4,3)$ words are the directed edges $i\mapsto 6i\pmod{11}$ forming one 10-cycle, so every automorphism is $i\mapsto a i\pmod{11}$ ($a\in\mathbb F_{11}^\times$); all ten preserve the residue condition. The element $i\mapsto3i\pmod{11}$ has cycle type $5^2 1$ and fixes exactly 3 words, all in $W_{1768}$; the element $i\mapsto-1\cdot i\pmod{11}$ has cycle type $2^5 1$ and fixes 56 words, all in $W_{1768}$. Hence $W_{1768}$ is invariant under $C_5(5^2,1)$ and $C_2(2^5,1)$, consistent with Theorem 1 being a size-1769 obstruction only.

## Verification chain

`verify.py` rebuilds everything from raw multisets with the Python standard library: W7/W6/W5, all 18 rows and capacities, the dual identity, exact rational Gauss-Jordan enumeration of the 4,398 profiles (canonical SHA-256 anchored), and all orbit/fixed-word/self-collision tables. It reproduces the 504 fixed-word pairwise conflict clauses and all 4,398 C7 CNFs, splits them into 3,904 empty-clause trivial and 494 nontrivial instances, matches the canonical clause-multiset SHA-256 of every shipped proof CNF, and runs the freshly compiled `mini_drat.c` on all 494 C7 proofs and on the three $x_{14}$ proofs (all `MINI_DRAT_VERIFIED`, 0 RAT). It audits the pure-Python sequential counter on truth tables and runs planted positive and corrupted negative controls on each of the four encoders (C7 fixed-profile, C5, C3(3^1,1^8), C2(2,1^9)). `AutObstructions.lean` compiles under Lean 4.37.0 with 21 axiom reports, all standard axioms only. `replay.sh` checks `SHA256SUMS`, Lean version/axioms/source guards, and runs `verify.py`, ending with `REPLAY PASS`.
