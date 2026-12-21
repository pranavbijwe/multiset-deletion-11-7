# A bound for single-deletion multiset codes on eleven symbols

**Theorem.** Let $M(11,7)$ be the maximum size of a family of size-seven multisets on eleven symbols in which distinct members have disjoint sets of size-six submultisets. Then
$$
1768 \le M(11,7) \le 1769.
$$

For the lower bound, label the symbols by residues modulo 11 and take all multisets whose entries sum to zero modulo 11, counting repetitions. A size-six multiset has exactly one extension in this family, since its sum determines the missing symbol. Translating all entries by one shifts the sum by seven, so all eleven residue classes have equal size. Each contains $\binom{17}{7}/11=1768$ multisets.

For the upper bound, fix a family of size $M$. We first obtain eighteen counting inequalities that give $M\le1770$. At size 1770 these inequalities leave little slack. We show that this forces most symbols to be absent from a particular role in the family, contradicting a lower bound on how often that role occurs.

## 1. Counting by type

A word is a member of the family. Its type lists its positive multiplicities in decreasing order. For example, 52 means five copies of one symbol and two of another. Use the following order for the counts $x_k$, so $M=\sum_k x_k$.

```text
 k    0  1  2   3  4   5    6   7   8    9    10    11     12      13       14
type  7 61 52 511 43 421 4111 331 322 3211 31111  2221  22111  211111  1111111
```

Write row $r_k$ as $A_k x\le b_k$ and its slack as $s_k=b_k-A_kx$. All counts and slacks are nonnegative integers.

A shadow is obtained by deleting one occurrence of a present symbol. Distinct choices of symbol give different shadows, and distinct words cannot share one. For a type with $d$ parts of which $m_h$ have size $h$, there are
$$
\frac{11!}{(11-d)!\prod_h m_h!}
$$
multisets of that type, by assigning distinct symbols to parts and forgetting permutations of equal parts. This is the capacity in each of rows 0 through 10. Each coefficient counts the parts whose decrement gives the indicated shadow type after dropping zeros and sorting.

```text
row   shadow   inequality
 0    6        x0 + x1                         ≤ 11
 1    51       x1 + x2 + 2x3                  ≤ 110
 2    42       x2 + x4 + x5                   ≤ 110
 3    411      x3 + x5 + 3x6                  ≤ 495
 4    33       x4 + x7                        ≤ 55
 5    321      x5 + 2x7 + 2x8 + 2x9           ≤ 990
 6    3111     x6 + x9 + 4x10                 ≤ 1320
 7    222      x8 + x11                       ≤ 165
 8    2211     x9 + 3x11 + 3x12               ≤ 1980
 9    21111    x10 + 2x12 + 5x13              ≤ 2310
10    111111   x13 + 7x14                     ≤ 462
```

Fix a size-five multiset $Q$. Draw an edge between distinct symbols $u,v$ if adding them to $Q$ gives a word. Two edges sharing $u$ would give two words with common shadow $Q+u$. Thus the edges form a matching, with at most five edges. For type 32, restricting both endpoints to the nine symbols outside $Q$ gives at most four edges. Sum over all $Q$ of the indicated type. Each coefficient counts unordered pairs of distinct parts whose simultaneous decrement yields that type. In row 13 both decremented parts must be singletons, exactly the condition that both endpoints lie outside $Q$.

```text
row   residual   inequality
11    41         x2 + 2x3 + x5 + 3x6           ≤ 550
12    32         x4 + x5 + 2x7 + x9            ≤ 550
13    32 outside x9                            ≤ 440
14    221        x7 + 2x8 + 2x9 + 3x11 + 3x12 ≤ 2475
```

## 2. Marking an ordered pair

Fix distinct symbols $i,j$. Write $T(p,q)$ for the count of words of type $T$ with multiplicities $p,q$ at $i,j$, respectively. The last column sums this count over all 110 ordered pairs by counting the choices of the two roles in one word.

```text
variable    type and roles    sum
a           4111(4,1)         3x6
c           3211(3,2)          x9
e           3211(3,1)         2x9
g           31111(3,1)        4x10
H           331(3,3)          2x7
B           511(5,1)          2x3
F           421(4,2)           x5
I           322(3,2)          2x8
C           52(5,2)            x2
D           43(4,3)            x4
P           421(4,1)           x5
```

Count shadows with the specified roles, retaining the following contributions.

```text
shadow       inequality
33(3,3)      H + D             ≤ 1
51(5,1)      B + C             ≤ 1
42(4,2)      F + C + D         ≤ 1
411(4,1)     B + F + 2a + P    ≤ 9
321(3,2)     F + H + I + 2c    ≤ 9
321(3,1)     e + I + P         ≤ 9
3111(3,1)    a + c + e + 3g    ≤ 36
```

The remaining symbols in the shadow can be chosen in one, nine or $\binom92=36$ ways. A coefficient counts deletions leaving both marked multiplicities as specified. For example, $P$ contributes to 411 by deleting from the double and to 321 by deleting from the quadruple. A word counted by $g$ has three singletons other than $j$ available for deletion. Omitting contributions only weakens an upper bound. For the slack calculation below we need exact accounting in three rows. In 51 the only missing extension is $61(6,1)$. The 42 and first 321 rows include every extension, obtained by adding to each present symbol or adding an absent symbol.

## 3. Three more global inequalities

**Row 15.** Put $t=a+c+e$ and $u=t+2g$. Since $a,c\le4$ and $e\le9$, we have $3u=t+2(t+3g)\le17+72=89$, hence $u\le29$.

Fix $i$. Let $G,J,K,N,R$ count words of types 4111, 3211, 31111, 511, 421, respectively, whose largest part occurs at $i$. Summing over the ten choices of $j$ gives $3G+3J+8K\le290$. Counting 3111 shadows with their triple at $i$ gives $G+J+4K\le\binom{10}3=120$. Add, divide by four and round down to obtain $G+J+3K\le102$. Summing over $i$ gives row 15.

**Row 16.** Define
$$
L_{16}=u+(B+C)+(F+C+D)+(F+H+I+2c)+H-C.
$$
The four terms before $H-C$ sum to at most $29+1+1+9=40$. To exceed 40 requires $H=1,C=0$ and equality in all four bounds. This gives $D=0$, $B=F=1$, $a\le3$ and $I+2c=7$. Thus $c\le3$, $I\ge1$ and $e\le8$. Now $t\le14$ gives $3u\le86$, contradicting $u=29$. Therefore $L_{16}\le40$.

**Row 17.** Weight the seven marked shadow inequalities in order by $(2,2,1,1,1,2,1)$. Their sum is
$$
3L_{17}=3(a+c+e+g+H+B+F+I+C+D+P)\le77.
$$
Hence $L_{17}\le25$. Summing the two local bounds over ordered pairs gives the last two rows below.

```text
15   x6 + x9 + 3x10                                       ≤ 1122
16   x2 + 2x3 + x4 + 2x5 + 3x6 + 4x7 + 2x8 + 5x9 + 8x10 ≤ 4400
17   x2 + 2x3 + x4 + 2x5 + 3x6 + 2x7 + 2x8 + 3x9 + 4x10 ≤ 2750
```

## 4. What equality forces at one symbol

Call an ordered pair regular if all five of the following hold.
$$
B+C=1,\quad F+C+D=1,\quad F+H+I+2c=9,\quad L_{16}=40,\quad L_{17}=25.
$$
Their total slack over all ordered pairs is
$$
E=s_1+x_1+s_2+s_5+s_{16}+s_{17}.
$$
Indeed, each 51, 42 or 321 shadow determines a unique ordered pair in the roles used here, and the 51 count omitted one contribution per word of type 61. The last two rows are sums of the local bounds. Every irregular pair contributes at least one unit, so at most $E$ first symbols have any irregular outgoing pair.

For a regular pair, substituting the first three equalities into $L_{16}$ and subtracting $L_{17}$ from $L_{16}$ give, respectively,
$$
u=29-H+C,\qquad 2c+g+H+F-P=15.
$$
We claim $c+H-C=4$. Since $u\le29$, we have $C\le H$, and both are binary. Also $g\le36-u$ because $u+g=t+3g\le36$.

* If $H=C=0$, then $g\le7$ and $F\le1$, so $2c\ge15-7-1=7$. Thus $c=4$.
* If $H=C=1$, then $g\le7$ and $F=0$, so again $2c\ge7$ and $c=4$.
* If $H=1,C=0$, then $D=0,F=1$ and $g\le8$. Thus $2c\ge15-8-1-1=5$, while $I+2c=7$ gives $c\le3$. Hence $c=3$.

Substitution now gives two identities for every regular pair.
$$
c+g+C+F=11+P,\qquad a+c+e+3g+C+F=36+P.
$$

Suppose all ten pairs starting at $i$ are regular. Set $T=\sum_{j\ne i} C$, the number of words of type 52 with five copies of $i$. Use the counts $G,J,K,N,R$ from row 15. As $j$ varies, both $F$ and $P$ sum to $R$, since each 421 word with four copies of $i$ has one double and one singleton. The two identities therefore give
$$
J+4K+T=110,\qquad 3G+3J+12K+T=360.
$$
Also $3G\le40$ from $a\le4$, and $2N+T=10$ from $B+C=1$. Subtracting three times the first displayed equation from the second gives $3G=30+2T$. Consequently $T\le5$ and $3\mid T$. Since $T$ is even, it vanishes.

For every other first symbol, $T\le10$ by $C\le1$. Each 52 word has just one symbol of multiplicity five, so summing over first symbols proves
$$
\boxed{x_2\le 10E}.
$$

## 5. Excluding size 1770

Take the following two vectors in row order from 0 through 17.

```text
v = (1680,300,840,0,634,94,0,576,116,288,240,334,0,0,252,60,97,109)
d = (   0,  4,  8,0,  2, 6,0,  0, -4,  0,  0,  6,0,0,  4,12, 1,-11)
```

Multiply the **equalities** $A_kx+s_k=b_k$ by these entries and sum. Collecting coefficients gives
$$
1680M+300x_1+v\cdot s=2973960,\qquad
4x_1+8x_2+d\cdot s=264.
$$
The first identity implies $M\le1770$. At equality we must have $300x_1+v\cdot s=360$. Only the positive weights at most 360 can contribute.

For completeness, the possible sums can be checked directly. A term of size 334, 300, 288, 252 or 240 leaves respectively 26, 60, 72, 108 or 120. With minimum cost 60 only 60 and 120 are attainable among these remainders, both using copies of 60. Otherwise the costs are 60, 94, 97, 109 and 116. An even number of odd costs is necessary, hence zero or two. Two leave 166, 154 or 142. Each allows at most two even costs, and only $154=94+60$ works. With no odd costs, the equation is $60p+94q+116r=360$. Reducing modulo four forces $q$ even, so $q=0$ or $2$. For $q=0$, reduction modulo 60 gives $15\mid r$, forcing $r=0$. For $q=2$, neither $r=0$ nor $r=1$ leaves a multiple of 60.

The table lists all nonzero entries among $x_1$ and the positive-weight slacks. The zero-weight slacks occur in neither $d\cdot s$ nor $E$. Thus the second identity determines $x_2$ in each case.

| Nonzero entries | $x_2$ | $E$ | $10E$ |
|---|---:|---:|---:|
| $x_1=s_{15}=1$ | 31 | 1 | 10 |
| $s_1=s_{15}=1$ | 31 | 1 | 10 |
| $s_{10}=1,\ s_{15}=2$ | 30 | 0 | 0 |
| $s_5=s_{15}=s_{16}=s_{17}=1$ | 32 | 3 | 30 |
| $s_{15}=6$ | 24 | 0 | 0 |

Every row contradicts $x_2\le10E$. This proves $M(11,7)\le1769$.

## Reproduction

The argument above can be checked by hand. With Python 3 and SymPy, run `python3 audit.py` in this directory with assertions enabled. [audit.py](audit.py) independently recovers the five profiles by solving the fourteen positive-weight rows together with the value of $x_1$ over the rationals. The coefficient matrix has determinant 3360, so each allocation yields at most one profile.

Run `lean Local.lean` and `lean Global.lean` with Lean 4.37.0. [Local.lean](Local.lean) checks the integer implications for pairs and first symbols. [Global.lean](Global.lean) checks the bound 1770 from the stated counting inequalities. The combinatorial identifications and final exclusion of 1770 are proved above.
