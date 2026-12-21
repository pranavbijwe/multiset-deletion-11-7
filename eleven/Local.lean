import Std
set_option maxHeartbeats 5000000

/-- The universal local ordered-pair bound L17 <= 25. -/
theorem localBound (a c e g H B F I C D P : Nat)
 (h33 : H+D ≤ 1)
 (h51 : B+C ≤ 1)
 (h42 : F+C+D ≤ 1)
 (h411 : B+F+2*a+P ≤ 9)
 (h321 : F+H+I+2*c ≤ 9)
 (he : e+I+P ≤ 9)
 (hs : a+c+e+3*g ≤ 36) :
 a+c+e+g+H+B+F+I+C+D+P ≤ 25 := by
 omega
#print axioms localBound

/-- Weighted form 3 L17 <= 77; integrality gives L17 <= 25. -/
theorem triple (a c e g H B F I C D P : Nat)
 (h33 : H+D ≤ 1)
 (h51 : B+C ≤ 1)
 (h42 : F+C+D ≤ 1)
 (h411 : B+F+2*a+P ≤ 9)
 (h321 : F+H+I+2*c ≤ 9)
 (he : e+I+P ≤ 9)
 (hs : a+c+e+3*g ≤ 36) :
 3*(a+c+e+g+H+B+F+I+C+D+P) ≤ 77 := by omega
#print axioms triple

/-- The local L16 <= 40 bound (without the P variable, which does not occur). -/
theorem pair16 (a c e g H B F I C D : Nat)
 (h33 : H+D ≤ 1)
 (h51 : B+C ≤ 1)
 (h42 : F+C+D ≤ 1)
 (h411 : B+F+2*a ≤ 9)
 (h321 : F+H+I+2*c ≤ 9)
 (he : e+I ≤ 9)
 (hs : a+c+e+3*g ≤ 36) :
 a+3*c+e+2*g+2*H+B+2*F+I+C+D ≤ 40 := by
 have ht : a+c+e+2*g ≤ 29 := by omega
 by_cases hi : I = 0
 · omega
 · omega
#print axioms pair16

/-- Pair-level consequence a+c+e+2g <= 29. -/
theorem pair15 (a c e g : Nat) (h : 2*a ≤ 9) (j : 2*c ≤ 9)
 (k : e ≤ 9) (m : a+c+e+3*g ≤ 36) : a+c+e+2*g ≤ 29 := by omega
#print axioms pair15

/-- Fixed-symbol aggregation giving G + J + 3K <= 102. -/
theorem row15 (G J K : Nat) (h : 3*G+3*J+8*K ≤ 290)
 (j : G+J+4*K ≤ 120) : G+J+3*K ≤ 102 := by omega
#print axioms pair15
#print axioms row15

/-- Consequences of a regular ordered pair. -/
theorem normalPair (a c e g H B F I C D P : Nat)
 (h33 : H+D ≤ 1)
 (h51 : B+C = 1)
 (h42 : F+C+D = 1)
 (h411 : B+F+2*a+P ≤ 9)
 (h321 : F+H+I+2*c = 9)
 (_he : e+I+P ≤ 9)
 (hs : a+c+e+3*g ≤ 36)
 (h16 : a+3*c+e+2*g+2*H+B+2*F+I+C+D = 40)
 (h17 : a+c+e+g+H+B+F+I+C+D+P = 25) :
 a ≤ 4 ∧ c+g+C+F = 11+P ∧ a+c+e+3*g+C+F = 36+P := by
 by_cases hh : H = 0
 · omega
 · by_cases hc : C = 0
   · omega
   · omega

/-- For a first symbol whose ten pairs are all regular, the C-sum T is zero. -/
theorem normalSymbol (G J K N T R : Nat)
 (ha : 3*G ≤ 40)
 (hb : 2*N+T = 10)
 (hcg : J+4*K+T+R = 110+R)
 (hs : 3*G+3*J+12*K+T+R = 360+R) : T = 0 := by omega
#print axioms normalPair
#print axioms normalSymbol
