# A parity-weighted shadow bound: \(M(10,7)\le 1161\)

## Statement

Let the alphabet have \(10\) symbols.  A *word* is a multiset of size \(7\) on this
alphabet.  Its *single-deletion shadow* is the set of distinct size-\(6\)
multisets obtained by deleting one element.  Let \(\mathcal C\) be a family of
size-\(7\) words with pairwise disjoint single-deletion shadows.  Then
\[
|\mathcal C|\le 1161.
\]
Equivalently, \(M(10,7)\le 1161\), where \(M(10,7)\) is the maximum size of such
a family on \(10\) symbols.  This note proves the upper bound only.

## 1. Notation

Write a *pattern* as the partition of the multiplicities in weakly decreasing
order, e.g. \(421\) means one symbol of multiplicity \(4\), one of multiplicity
\(2\), and one of multiplicity \(1\).  For a size-\(7\) pattern \(P\), let \(x_P\)
be the number of words of pattern \(P\) in \(\mathcal C\), and put
\[
N=|\mathcal C|=\sum_P x_P.
\]
For a size-\(6\) pattern \(Q\), let \(s_Q\) be the number of size-\(6\)
multisets of pattern \(Q\) that are *unused*, i.e. are not a single-deletion
shadow of any word in \(\mathcal C\).  Since the shadows of words in
\(\mathcal C\) are pairwise disjoint, every size-\(6\) multiset is either a
shadow of exactly one word of \(\mathcal C\), or is unused.

For a fixed symbol \(\alpha\), let \(y_{P,r}\) (suppressing \(\alpha\) in the
notation) be the number of words of pattern \(P\) in \(\mathcal C\) in which
\(\alpha\) appears with multiplicity \(r\).  Summed over all \(10\) symbols
\(\alpha\), each word of pattern \(P\) contributes once for every symbol
occurring in it, with the corresponding multiplicity; a symbol absent from a
word has multiplicity \(0\).

## 2. The triple bound

### Lemma 1
\[
x_{1111111}\le 13.
\]

**Proof.**  A word of pattern \(1111111\) is a \(7\)-element subset of the
\(10\)-element alphabet.  If two distinct such subsets \(A,B\) met in \(6\)
elements, deleting the unique element of \(A\setminus B\) from \(A\) and the
unique element of \(B\setminus A\) from \(B\) would give the same size-\(6\)
set, contradicting disjoint shadows.  Hence \(|A\cap B|\le 5\).  Passing to
complements in the \(10\)-element alphabet, the complementary triples satisfy
\(|A^c\cap B^c|=10-|A\cup B|=|A\cap B|-4\le 1\).

Fix any alphabet symbol \(v\).  The triples containing \(v\) have pairwise
disjoint pairs of other symbols among the remaining \(9\) symbols, so at most
\(\lfloor 9/2\rfloor=4\) of them contain \(v\).  Summing degrees over the \(10\)
symbols gives
\[
3x_{1111111}\le 10\cdot 4=40,
\]
so \(x_{1111111}\le \lfloor 40/3\rfloor=13\).  Let
\[
p_k=13-x_{1111111}\ge 0
\]
be the nonnegative slack.  \(\square\)

## 3. Fixed-symbol shadow equations and parity

Fix one symbol \(\alpha\).  A size-\(7\) word contributes one deletion shadow
for each distinct symbol value occurring in it.  We select the following seven
shadow types \((Q,r)\), where \(Q\) is the pattern of the resulting size-\(6\)
shadow and \(r\) is the multiplicity of \(\alpha\) in that shadow.  The
fifteen role variables below are the only ones that can produce a shadow of
one of these seven types:

\[
\begin{array}{c|ccccccccccccccc}
\text{letter}&i&j&a&b&c&d&e&f&g&h&k&l&m&n&z\\ \hline
\text{role }(P,r)&61/6&61/1&511/1&511/5&52/5&52/2&43/3&43/4&421/2&421/4&421/1&4111/1&331/3&322/3&3211/3
\end{array}
\]

Thus, for example, \(b=y_{511,5}\) counts words of pattern \(511\) in which
the fixed symbol \(\alpha\) is the multiplicity-\(5\) symbol.  Adding the
number of unused shadows of type \((Q,r)\) gives the following seven exact
equations for every symbol \(\alpha\):

\[
\begin{array}{rcll}
51/1  &:& j+d+a+p &= 9\\
51/5  &:& i+c+2b+q &= 9\\
42/2  &:& d+e+g+r &= 9\\
42/4  &:& c+f+h+s &= 9\\
411/1 &:& a+g+k+2l+t &= 72\\
33/3  &:& e+f+m+u &= 9\\
321/3 &:& h+m+2n+2z+v &= 72
\end{array}
\tag{1}
\]

Here \(p,q,r,s,t,u,v\) are the numbers of unused size-\(6\) shadows of the
corresponding types with \(\alpha\) in the indicated multiplicity.  The
right-hand capacities count the size-\(6\) multisets of that type on all \(10\)
symbols.  For instance, for \(411/1\) the fixed symbol \(\alpha\) is one of the
two singletons; choosing the multiplicity-\(4\) symbol (\(9\) choices) and the
other singleton (\(8\) choices) gives \(9\cdot 8=72\).  The other capacities
are \(9,9,9,9,9,72\) for the analogous choices of one or two other symbols.
These equations follow by summing, over all words of \(\mathcal C\) and all
unused shadows, the exact count of distinct deletions producing each type;
they are also checked by exhaustive enumeration in `Verify.py`.

### Lemma 2 (parity cut)
\[
D:=2x_{61}+x_{421}+2s_{51}+2s_{42}+2s_{411}+2s_{33}+s_{321}\ge 10.
\]

**Proof.**  Summing the seven equations (1) at a fixed symbol \(\alpha\) gives
\[
i+j+k+2R_\alpha+p+q+r+s+t+u+v=189,
\]
where \(R_\alpha\ge 0\) is the sum of the twelve role variables having even
total coefficient \(2\) (all letters in the table except \(i,j,k\)).  Since
\(189\) is odd,
\[
i+j+k+p+q+r+s+t+u+v=189-2R_\alpha
\]
is a nonnegative odd integer, hence at least \(1\).

Now sum over the \(10\) choices of \(\alpha\).  The contribution of
\(i+j+k\) is \(2x_{61}+x_{421}\): each \(61\) word has one multiplicity-\(6\)
symbol and one multiplicity-\(1\) symbol, and each \(421\) word has one
multiplicity-\(1\) symbol.  The unused slacks contribute according to the
multiplicities in the shadow pattern: a \(51\) shadow has one symbol of
multiplicity \(1\) and one of multiplicity \(5\) (\(p+q\)), a \(42\) shadow has
one of multiplicity \(2\) and one of multiplicity \(4\) (\(r+s\)), a \(411\)
shadow has two singleton symbols (\(t\)), a \(33\) shadow has two tripled
symbols (\(u\)), and a \(321\) shadow has one tripled symbol (\(v\)).  Hence
\[
\sum_\alpha (i+j+k+p+q+r+s+t+u+v)
=2x_{61}+x_{421}+2s_{51}+2s_{42}+2s_{411}+2s_{33}+s_{321}=D.
\]
Each of the ten summands is at least \(1\), so \(D\ge 10\).  \(\square\)

The arithmetic implication in Lemma 2 is also verified by the Lean theorem
`localCut` in `Bound.lean`.

## 4. Weighted shadow identity

Assign weights to size-\(6\) patterns as follows.  The capacities are the
numbers of size-\(6\) multisets of each pattern on \(10\) symbols.

\[
\begin{array}{c|rrrrrrrrrrr}
Q&6&51&42&411&33&321&3111&222&2211&21111&111111\\ \hline
\text{capacity}&10&90&90&360&45&720&840&120&1260&1260&210\\
W(Q)&30&12&18&8&12&9&6&12&6&6&0
\end{array}
\tag{2}
\]

The sum of the weighted capacities (the last pattern has weight \(0\)) is
\[
30\cdot10+12\cdot90+18\cdot90+8\cdot360+12\cdot45+9\cdot720
+6\cdot840+12\cdot120+6\cdot1260+6\cdot1260=34500.
\tag{3}
\]

For every size-\(7\) word, sum \(W\) over its *distinct* single-deletion
shadows (each deletion of a distinct symbol value gives a shadow) and add
\(30\) if the word is a \(7\)-set (pattern \(1111111\)).  The result depends
only on the word's pattern and is listed in the following complete table of
the fifteen patterns of \(7\).

\[
\begin{array}{c|l|c|c|c|c}
P & \text{distinct deletion shadow patterns (with multiplicity)}
& \text{shadow weight} & 30\cdot[P=1^7] & \text{total} & \text{excess}\\ \hline
1111111 & 111111\ (7) & 0 & 30 & 30 & 0\\
211111  & 111111\ (1),\ 21111\ (5) & 30 & 0 & 30 & 0\\
22111   & 21111\ (2),\ 2211\ (3) & 30 & 0 & 30 & 0\\
31111   & 21111\ (1),\ 3111\ (4) & 30 & 0 & 30 & 0\\
2221    & 2211\ (3),\ 222\ (1) & 30 & 0 & 30 & 0\\
3211    & 2211\ (1),\ 3111\ (1),\ 321\ (2) & 30 & 0 & 30 & 0\\
4111    & 3111\ (1),\ 411\ (3) & 30 & 0 & 30 & 0\\
322     & 222\ (1),\ 321\ (2) & 30 & 0 & 30 & 0\\
331     & 321\ (2),\ 33\ (1) & 30 & 0 & 30 & 0\\
421     & 321\ (1),\ 411\ (1),\ 42\ (1) & 35 & 0 & 35 & 5\\
511     & 411\ (1),\ 51\ (2) & 32 & 0 & 32 & 2\\
43      & 33\ (1),\ 42\ (1) & 30 & 0 & 30 & 0\\
52      & 42\ (1),\ 51\ (1) & 30 & 0 & 30 & 0\\
61      & 51\ (1),\ 6\ (1) & 42 & 0 & 42 & 12\\
7       & 6\ (1) & 30 & 0 & 30 & 0
\end{array}
\tag{4}
\]

Thus for every word \(w\) of pattern \(P\),
\[
\sum_{\substack{y\text{ a distinct}\\\text{deletion shadow of }w}}W(\operatorname{pat}(y))
+30\cdot[P=1111111]
=30+e(P),
\tag{5}
\]
where \(e(61)=12\), \(e(421)=5\), \(e(511)=2\), and \(e(P)=0\) otherwise.

Now sum the global shadow equations \(\text{used}_Q+s_Q=\text{capacity}(Q)\)
for each pattern \(Q\), weighted by \(W(Q)\).  By (3), the shadow-row
weighted constant is \(34500\).  By (5), the contribution of all used shadows
is \(30N+12x_{61}+5x_{421}+2x_{511}-30x_{1111111}\).  Adding the unused
weights and the triple row \(30(x_{1111111}+p_k)=390\) from Lemma 1 raises the
constant to \(34500+390=34890\), giving
\[
30N+12x_{61}+5x_{421}+2x_{511}+W_{\text{unused}}
-30x_{1111111}
+30(x_{1111111}+p_k)
=34890,
\]
where
\[
W_{\text{unused}}
=30s_6+12s_{51}+18s_{42}+8s_{411}+12s_{33}+9s_{321}
+6s_{3111}+12s_{222}+6s_{2211}+6s_{21111}.
\]
Equivalently, defining the nonnegative remainder
\[
R=30s_6+4s_{51}+10s_{42}+4s_{33}+5s_{321}+6s_{3111}
+12s_{222}+6s_{2211}+6s_{21111}+30p_k+4x_{61}+x_{421}+2x_{511}\ge 0,
\]
we obtain the exact identity
\[
30N+4D+R=34890.
\tag{6}
\]
Indeed, \(4D\) contributes \(8x_{61}+4x_{421}\) and adds the missing weight
to the unused variables \(s_{51},s_{42},s_{411},s_{33},s_{321}\), bringing the
excess and unused terms to exactly those in the weighted sum.  The identity
(6) is also checked coefficient-by-coefficient by `Verify.py` and by the Lean
theorem `globalCut` in `Bound.lean`.

## 5. Conclusion

By Lemmas 1 and 2, \(D\ge 10\) and \(R\ge 0\).  Therefore (6) gives
\[
30N\le 34890-4\cdot10=34850.
\]
Since \(30\cdot1161=34830\le34850<34860=30\cdot1162\), integrality yields
\[
N\le 1161.
\]
This proves \(M(10,7)\le 1161\), as claimed.  \(\square\)

## 6. Exact verification and negative checks

All companion files are standalone and use only relative names.

* `Verify.py` (Python standard library only, assertions required) enumerates
  all \(5005=\binom{15}{6}\) size-\(6\) multisets and all
  \(11440=\binom{16}{7}\) size-\(7\) words.  It checks:
  1. all global and fixed-symbol capacities in (1)--(2) by direct counting;
  2. the seven local shadow equations for every word and every one of the
     \(10\) symbols;
  3. the odd-capacity sum \(189\), the role-coefficient parity pattern, and
     the derivation of the polynomial \(D\);
  4. the per-word weighted identity (5) for all \(11440\) words;
  5. the weighted capacity total \(34890\) in (3), including the triple bound;
  6. the global polynomial identity (6) coefficient-by-coefficient;
  7. the final integer arithmetic in Section 5.
* `negative_checks.py` corrupts twelve certificates (capacities, local role
  coefficients, parity capacity, weights, excesses, triple cap, global row
  weight/capacity/coefficient, final total, and a too-strong bound) and
  verifies that `Verify.py` rejects every one.
* `Bound.lean` proves the two arithmetic implications (`localCut` and
  `globalCut`) in Lean 4.37.0 and prints their axioms.
* `replay.sh` runs the verifier with Python assertions on, runs all negative
  checks, checks the Lean toolchain version is 4.37.0, compiles `Bound.lean`,
  and checks that the only axioms are `propext`, `Classical.choice`, and
  `Quot.sound`.

Run from this directory:
```
./replay.sh
```

## 7. Scope

This is an exact combinatorial proof of the upper bound
\(M(10,7)\le 1161\).  The Lean file formalizes the two arithmetic reductions;
the shadow-counting, parity, triple, and weighted-counting interpretations are
proved above by hand and checked exhaustively by `Verify.py`.  The argument
does not determine the exact value of \(M(10,7)\), and no novelty or priority
claim is made.
