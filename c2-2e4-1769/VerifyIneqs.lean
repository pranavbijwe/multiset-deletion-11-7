-- Formal Lean 4 verification of all 5 local per-pair SLVEC_EXPR bounds from the 7 W6 shadow-class INEQS
-- Zero sorry, zero custom axioms.

theorem slvec0_bound (a c e g H B F I C D Pv : Nat)
    (h0 : 2*a + B + F + Pv ≤ 9)
    (h1 : 2*c + H + F + I ≤ 9)
    (h2 : e + I + Pv ≤ 9)
    (h3 : a + c + e + 3*g ≤ 36)
    (h4 : H + D ≤ 1)
    (h5 : F + C + D ≤ 1)
    (h6 : B + C ≤ 1) :
    a + 2*c + e + 2*g + H + B + F + I + C ≤ 35 := by
  omega

theorem slvec1_bound (a c e g H B F I C D Pv : Nat)
    (h0 : 2*a + B + F + Pv ≤ 9)
    (h1 : 2*c + H + F + I ≤ 9)
    (h2 : e + I + Pv ≤ 9)
    (h3 : a + c + e + 3*g ≤ 36)
    (h4 : H + D ≤ 1)
    (h5 : F + C + D ≤ 1)
    (h6 : B + C ≤ 1) :
    a + 2*c + e + 2*g + H + B + 2*F + I + 2*C + D ≤ 36 := by
  omega

theorem slvec2_bound (a c e g H B F I C D Pv : Nat)
    (h0 : 2*a + B + F + Pv ≤ 9)
    (h1 : 2*c + H + F + I ≤ 9)
    (h2 : e + I + Pv ≤ 9)
    (h3 : a + c + e + 3*g ≤ 36)
    (h4 : H + D ≤ 1)
    (h5 : F + C + D ≤ 1)
    (h6 : B + C ≤ 1) :
    a + 2*c + e + 2*g + H + 2*B + F + I + 2*C ≤ 36 := by
  omega

theorem slvec3_bound (a c e g H B F I C D Pv : Nat)
    (h0 : 2*a + B + F + Pv ≤ 9)
    (h1 : 2*c + H + F + I ≤ 9)
    (h2 : e + I + Pv ≤ 9)
    (h3 : a + c + e + 3*g ≤ 36)
    (h4 : H + D ≤ 1)
    (h5 : F + C + D ≤ 1)
    (h6 : B + C ≤ 1) :
    a + 3*c + e + 2*g + 2*H + B + 2*F + I + C + D ≤ 40 := by
  -- Note: 2*(h1) + (h0) + ... wait: check integer combination:
  -- h3: a+c+e+3g <= 36; h1: 2c+H+F+I <= 9; h0: 2a+B+F+Pv <= 9; h2: e+I+Pv <= 9
  -- Split on the 0/1 variables (H,B,F,C,D) or on g <= 6:
  have : F ≤ 1 := by omega
  have : C ≤ 1 := by omega
  have : D ≤ 1 := by omega
  have : H ≤ 1 := by omega
  have : B ≤ 1 := by omega
  by_cases hg1 : g ≤ 6
  · omega
  · by_cases hg2 : g ≥ 8
    · omega
    · have hg7 : g = 7 := by omega
      have : a ≤ 4 := by omega
      by_cases hH : H = 0 <;> by_cases hF : F = 0 <;> by_cases hB : B = 0 <;> omega

theorem slvec4_bound (a c e g H B F I C D Pv : Nat)
    (h0 : 2*a + B + F + Pv ≤ 9)
    (h1 : 2*c + H + F + I ≤ 9)
    (h2 : e + I + Pv ≤ 9)
    (h3 : a + c + e + 3*g ≤ 36)
    (h4 : H + D ≤ 1)
    (h5 : F + C + D ≤ 1)
    (h6 : B + C ≤ 1) :
    a + c + e + g + H + B + F + I + C + D + Pv ≤ 25 := by
  omega

#print axioms slvec0_bound
#print axioms slvec1_bound
#print axioms slvec2_bound
#print axioms slvec3_bound
#print axioms slvec4_bound
