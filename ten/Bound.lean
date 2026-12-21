import Std

/-!
Arithmetic certificates for the proof of M(10,7) <= 1161.

`localCut` checks the parity implication from the seven fixed-symbol shadow
equations.  `globalCut` checks the weighted-counting identity and the final
integer conclusion.  The combinatorial interpretation is proved in PROOF.md.
-/

theorem localCut
  (i j a b c d e f g h k l m n z
   p q r s t u v : Nat)
  (h1 : j + d + a + p = 9)
  (h2 : i + c + 2*b + q = 9)
  (h3 : d + e + g + r = 9)
  (h4 : c + f + h + s = 9)
  (h5 : a + g + k + 2*l + t = 72)
  (h6 : e + f + m + u = 9)
  (h7 : h + m + 2*n + 2*z + v = 72) :
  1 <= i + j + k + p + q + r + s + t + u + v := by
  omega

theorem globalCut
  (x7 x61 x52 x511 x43 x421 x4111 x331 x322 x3211 x31111
   x2221 x22111 x211111 x1111111
   s6 s51 s42 s411 s33 s321 s3111 s222 s2211 s21111 pk : Nat)
  (a : x7 + x61 + s6 = 10)
  (b : x61 + x52 + 2*x511 + s51 = 90)
  (c : x52 + x43 + x421 + s42 = 90)
  (d : x511 + x421 + 3*x4111 + s411 = 360)
  (e : x43 + x331 + s33 = 45)
  (f : x421 + 2*x331 + 2*x322 + 2*x3211 + s321 = 720)
  (g : x4111 + x3211 + 4*x31111 + s3111 = 840)
  (h : x322 + x2221 + s222 = 120)
  (i : x3211 + 3*x2221 + 3*x22111 + s2211 = 1260)
  (j : x31111 + 2*x22111 + 5*x211111 + s21111 = 1260)
  (l : x1111111 + pk = 13)
  (cut : 10 <= 2*x61 + x421 + 2*s51 + 2*s42 + 2*s411 + 2*s33 + s321) :
  x7 + x61 + x52 + x511 + x43 + x421 + x4111 + x331 + x322 + x3211 +
  x31111 + x2221 + x22111 + x211111 + x1111111 <= 1161 := by
  let N := x7 + x61 + x52 + x511 + x43 + x421 + x4111 + x331 + x322 +
    x3211 + x31111 + x2221 + x22111 + x211111 + x1111111
  let R := 30*s6 + 4*s51 + 10*s42 + 4*s33 + 5*s321 + 6*s3111 + 12*s222 +
    6*s2211 + 6*s21111 + 30*pk + 4*x61 + x421 + 2*x511
  have identity :
      30*N + 4*(2*x61 + x421 + 2*s51 + 2*s42 + 2*s411 + 2*s33 + s321) + R =
      30*(x7 + x61 + s6)
      + 12*(x61 + x52 + 2*x511 + s51)
      + 18*(x52 + x43 + x421 + s42)
      + 8*(x511 + x421 + 3*x4111 + s411)
      + 12*(x43 + x331 + s33)
      + 9*(x421 + 2*x331 + 2*x322 + 2*x3211 + s321)
      + 6*(x4111 + x3211 + 4*x31111 + s3111)
      + 12*(x322 + x2221 + s222)
      + 6*(x3211 + 3*x2221 + 3*x22111 + s2211)
      + 6*(x31111 + 2*x22111 + 5*x211111 + s21111)
      + 30*(x1111111 + pk) := by
    unfold N R
    grind
  rw [a, b, c, d, e, f, g, h, i, j, l] at identity
  clear a b c d e f g h i j l
  change N <= 1161
  omega

#print axioms localCut
#print axioms globalCut
