# An elementary upper bound for single-deletion multiset codes

**Theorem.** Let $M(11,7)$ be the maximum size of a family of size-$7$
multisets over an $11$-symbol alphabet whose single-deletion shadows are
pairwise disjoint. Then
$$
1768 \le M(11,7) \le 1772.
$$

The upper bound uses only double counting, two local cuts (an ordered-pair
bound and a fixed-symbol bound), and an exact integer dual certificate. It
does not enumerate codewords, orbits, or integer programs. The lower bound is
verified directly from an explicit deterministically regenerated family; see
`PROVENANCE.md`.

## 1. Words, types, and shadows

A word is a vector $x=(x_0,\dots,x_{10})\in\mathbb Z_{\ge0}^{11}$ with
$\sum_i x_i=7$. A single-deletion shadow is $x-e_i$ for any coordinate with
$x_i>0$. A code $\mathcal C$ is a set of words with pairwise disjoint shadows.

The type of a word is the partition of $7$ given by its positive coordinates
in nonincreasing order. The $15$ types, in order, are
$$
\begin{aligned}
&(7),(6,1),(5,2),(5,1,1),(4,3),(4,2,1),(4,1,1,1),(3,3,1),\\
&(3,2,2),(3,2,1,1),(3,1,1,1,1),(2,2,2,1),(2,2,1,1,1),(2,1,1,1,1,1),(1^7).
\end{aligned}
$$
Let $x_0,\dots,x_{14}$ count codewords of these types, so $M=\sum_{i=0}^{14}x_i$.

## 2. Shadow-capacity rows (rows 0–10)

For a partition $q$ of $6$ with $t$ parts and multiplicities $m_s$ of part
$s$, the number of length-$11$ multisets of type $q$ is
$$
N(q)=\frac{11!}{(11-t)!\prod_s m_s!}.
$$
If a coordinate of a codeword is decremented, the resulting shadow has sum
$6$. Because shadows are disjoint, for every $q$ the total number of
decrements of codewords whose shadow has type $q$ is at most $N(q)$. The
coefficient of $x_i$ is the number of positive coordinates of a type-$i$ word
whose decrement has sorted positive-part type $q$.

In the order
$$
(6),(5,1),(4,2),(4,1,1),(3,3),(3,2,1),(3,1,1,1),(2,2,2),(2,2,1,1),(2,1,1,1,1),(1^6),
$$
these are rows $0$ through $10$ of `Check.lean`, with right-hand sides
$$
11,\ 110,\ 110,\ 495,\ 55,\ 990,\ 1320,\ 165,\ 1980,\ 2310,\ 462.
$$

## 3. Matching rows (rows 11–14)

Fix a multiset $R$ of size $5$. For every codeword of the form $R+u+v$ with
distinct symbols $u,v$, draw the edge $uv$. Two edges meeting at $u$ would
give two codewords with the same shadow $R+u$, so these edges form a matching.
On $11$ symbols a matching has at most $5$ edges. If endpoints must lie
outside the support of a two-symbol $R$, only $9$ symbols are available, so
there are at most $4$ edges.

Summing over all $R$ of type $(4,1)$, $(3,2)$, $(3,2)$ with endpoints outside
the support, and $(2,2,1)$ gives rows $11,12,13,14$:
- there are $11\cdot10=110$ copies of type $(4,1)$ and of type $(3,2)$;
- there are $11\binom{10}{2}=495$ copies of type $(2,2,1)$.

The coefficient of a word type $p$ is the number of unordered pairs of
distinct coordinates whose double decrement leaves the specified type of $R$;
for the restricted row both decremented coordinates must be singletons. The
right-hand sides are
$$
110\cdot5=550,\qquad 110\cdot5=550,\qquad 110\cdot4=440,\qquad 495\cdot5=2475.
$$

## 4. Ordered-pair and fixed-symbol cuts (row 15)

Fix distinct symbols $i,j$. Let
- $a$ count type $(4,1,1,1)$ words with multiplicities $(4,1)$ at $(i,j)$;
- $c$ count type $(3,2,1,1)$ words with multiplicities $(3,2)$ at $(i,j)$;
- $e$ count type $(3,2,1,1)$ words with multiplicities $(3,1)$ at $(i,j)$;
- $g$ count type $(3,1,1,1,1)$ words with multiplicities $(3,1)$ at $(i,j)$.

**Pair-shadow bounds.** Decrementing either of the two singleton coordinates
other than $j$ in an $a$-word gives two distinct shadows of type $(4,1,1)$
with roles $i^4,j^1$, among $9$ possible outside symbols. Hence $2a\le9$, so
$a\le4$. Similarly each $c$-word gives two shadows $i^3,j^2,x$ among $9$, so
$2c\le9$ and $c\le4$. Deleting the other singleton from an $e$-word leaves $i^3,j^1,x^2$, with $9$ choices for $x$. Thus $e\le9$. Combining these bounds gives
$t:=a+c+e\le4+4+9=17$.

There are $\binom92=36$ shadows of type $(3,1,1,1)$ with roles $i^3,j^1$,
since two other symbols must be chosen. Decrementing the multiplicity-$4$
coordinate of an $a$-word, the multiplicity-$2$ coordinate of a $c$- or
$e$-word, or any of the three singleton coordinates other than $j$ of a
$g$-word produces respectively $1,1,1,3$ such shadows. Shadow disjointness
gives
$$
a+c+e+3g\le36.
$$
If $g\le6$, then $t+2g\le17+12=29$. If $g\ge7$, then
$t+2g=(t+3g)-g\le36-7=29$. Hence in all cases
$$
a+c+e+2g\le29. \tag{1}
$$

**Fixed-symbol consequence.** Fix a symbol $i$ and sum (1) over the ten
choices of $j\ne i$. Let $G,J,K$ be the numbers of codewords of types
$(4,1,1,1)$, $(3,2,1,1)$, $(3,1,1,1,1)$ whose multiplicity-$4$ or
multiplicity-$3$ coordinate is $i$. A type $(4,1,1,1)$ word contributes to
three choices of $j$; a type $(3,2,1,1)$ word contributes once as $c$ and
twice as $e$; a type $(3,1,1,1,1)$ word contributes to four choices of $j$.
Thus
$$
3G+3J+8K\le290.
$$
Also count shadows of type $(3,1,1,1)$ whose triple is at $i$: there are
$\binom{10}{3}=120$, and words of types $(4,1,1,1)$, $(3,2,1,1)$,
$(3,1,1,1,1)$ contribute $1,1,4$ respectively, giving
$$
G+J+4K\le120.
$$
Adding the two fixed-symbol inequalities gives
$
4(G+J+3K)\le410.
$
The counts are integers, so
$
G+J+3K\le102. \tag{2}
$
Summing (2) over all $11$ choices of $i$ counts each word of the three types once, with its corresponding weight, because the largest coordinate is unique. This gives row $15$:
$$
x_6+x_9+3x_{10}\le 11\cdot102=1122. \tag{3}
$$

## 5. Final weighted certificate

Use the $16$ rows $r_0,\dots,r_{15}$ listed in `Check.lean` (regenerated
byte-for-byte by `python3 verify.py --emit-lean`) with nonnegative weights
$$
W=(210,52,113,0,76,23,21,72,0,36,30,53,21,0,46,30).
$$
The weighted right-hand side is exactly
$$
\sum_{r=0}^{15}W_r B_r=372240.
$$
In the partition order of Section 1, the coefficient of each variable $x_i$
in $\sum_r W_r r_r$ is $210$ for every $i$, except that the coefficient of
$x_1$ (type $(6,1)$) is $262=210+52$ and the coefficient of $x_2$
(type $(5,2)$) is $218=210+8$. Therefore
$$
210M+52x_1+8x_2\le372240.
$$
Since $x_1,x_2\ge0$ and
$$
372240<372330=210\cdot1773,
$$
we obtain $M\le1772$ for every code:
$$
M(11,7)\le1772.
$$

## 6. Lower bound

A deterministic script `make_witness.py` regenerates the residue-$0$ family:
all length-$11$ nonnegative vectors with coordinate sum $7$ and checksum
$\sum_{i=0}^{10} i\,x_i\equiv0\pmod{11}$, in lexicographic order. Adding one modulo $11$ to every symbol moves the checksum by $7$, so the $11$ classes have equal size. Each contains $\binom{17}{7}/11=1768$ words. From a shadow, the missing symbol is the negative of the shadow checksum modulo $11$. This gives a unique original word. `verify_witness.py` checks they are distinct and that their
$8008$ single-deletion shadows are pairwise distinct and in fact exhaust all
$8008$ length-$11$ multisets of size $6$. Hence $1768\le M(11,7)$.

Combining both bounds,
$$
\boxed{1768\le M(11,7)\le1772.}
$$

## Scope and assumptions

- The model is unordered multisets over an $11$-symbol alphabet with repeated
  symbols allowed; a deletion removes one occurrence of any present symbol.
- The combinatorial argument is in prose; `Check.lean` formally verifies the
  two local integer implications and the final linear-combination inequality
  from the displayed counting rows, not the double-counting derivation itself.
- No enumeration of codewords or orbit vectors is used in the proof.
- No priority, novelty, or external peer-review certification is claimed.
