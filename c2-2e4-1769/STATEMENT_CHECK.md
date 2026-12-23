# Statement check — c2-2e4-1769

## Exact theorem proved
Let $\sigma=(0\,1)(2\,3)(4\,5)(6\,7)(8)(9)(10)\in S_{11}$. There is NO single-deletion multiset code $C\subseteq W_7$ of size $1{,}769$ invariant under $\sigma$. Since all permutations of cycle type $2^4 1^3$ are conjugate in $S_{11}$, no size-$1{,}769$ single-deletion multiset code on 11 symbols of degree 7 has an automorphism of cycle type $2^4 1^3$.

## Exact finite claims verified by replay
- Raw multisets $W_7,W_6,W_5$: `19,448 / 8,008 / 3,003`; all 18 global rows/caps derived inline.
- Exact size-$1{,}769$ profiles: `4,398` (via `7,765` slack allocations and exact rational Gauss–Jordan).
- Orbits of $\sigma$: `280` fixed words, `8,912` admissible free 2-orbits, `672` self-colliding free orbits; `168` fixed / `3,920` free shadow orbits; zero free-to-fixed shadow collisions.
- Independent soundness audit of `fixedpair_relax`: 11 disjoint roles; 7 `INEQS` equal exact $W_6$ shadow-class capacities; `389,780` local integer states all with nonnegative `SLVEC` slacks (max slacks `35,36,36,40,25`); 110 ordered-pair identities; outside 104 pairs = 52 free orbits with even role counts on all `280` fixed words and `8,912` free orbits; fixed-pair roles `4,5,6,8,9` with `f_cnt=1, a_cnt=0`; all gadget encodings exhaustive-tested.
- Exact partition: `2,392` fixed-infeasible + `2,006` fixed-feasible = `4,398` (disjoint, exhaustive).
- Byte-for-byte rebuilt CNFs:
  - `fixed_infeas_2392.cnf`: 16,998 vars, 148,927 clauses, 2,284,415 bytes, SHA-256 `724353b386f3d0e7989a6f9d017fee5d3d27bd973ce778223809e1c1ab568d38`.
  - `grouped_all2006.cnf`: 24,670 vars, 254,542 clauses, 4,005,623 bytes, SHA-256 `d6c1a51bf50eeb3740524dda9dcea4c924ec94c8a497a48f12caef006cf3128e`.
- Dual pure-RUP certificates:
  - `certs/fixed_infeas_2392_kis.core.drat.xz`: 134,280 bytes, SHA-256 `c8f2629c7a2eac094256a2904b37b1399ddd8aaf099da40cab435b5b331c5452`; `mini_drat` `steps=37619 rup=4474 rat=0 del=33145`.
  - `certs/grouped_all2006.trim.drat.xz`: 2,376,564 bytes, SHA-256 `54266577ff371bdba587b2f09752c38b74f07c4df98eb77acdd3a13a124626e6`; `mini_drat` `steps=245412 rup=85376 rat=0 del=160036`.
- Controls: dense planted $\sigma$-invariant code of `1,384` words / `5,990` disjoint shadows satisfies 100% of shared clauses of both CNFs; 8 corrupted negative controls yield immediate UP conflicts.

## Combined consequence (careful scope)
- Together with sibling packages (`../c3-1769/`, `../c3-32-1769/`, `../aut-obstructions/`, `../c2-2e2-1769/`, `../c2-2e3-1769/`), this eliminates `11 / 12` prime-order cycle types in $S_{11}$ at size `1,769`.
- Only ONE prime-order cycle type remains open: `2^5 1` (i.e. $C_2(2^5,1)$).

## Explicitly NOT claimed
- No claim about general non-symmetric $M(11,7)$ existence/nonexistence.
- No claim about `2^5 1` or non-prime-order automorphism groups.
- No claim about size `1,768` or other sizes.
- No priority or novelty claim.

## Formal layer
`VerifyIneqs.lean` proves all 5 local `SLVEC_EXPR` bounds in Lean 4 (pinned 4.37.0): `0 sorry`, `0 native_decide`, standard axioms only `[propext, Classical.choice, Quot.sound]`. The finite CNF/DRAT layer is verified by exact CNF rebuild + pure-RUP DRAT checker `mini_drat` + stdlib-only replay.
