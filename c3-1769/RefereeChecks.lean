/-
  RefereeChecks.lean — Independent Lean 4.37.1 Formal Verification of Core Algebraic,
  Analytic, and Combinatorial Steps in the C3(3^3, 1^2)-Invariant M(11,7) != 1769 Proof.

  ZERO `sorry`, ZERO custom axioms (all axioms audited via `#print axioms`).
-/
import Std
set_option maxHeartbeats 5000000

namespace RefereeC3Audit

/-! ## 1. All Five Local Marked-Pair Upper Bounds (Stage 5)
    Directly from the 7 marked ordered-pair shadow inequalities over `Nat`. -/

/-- Local bound Q <= 35. -/
theorem local_Q_le_35 (a c e g H B F I C D P : Nat)
    (h33 : H + D ≤ 1)
    (h51 : B + C ≤ 1)
    (h42 : F + C + D ≤ 1)
    (h411 : B + F + 2 * a + P ≤ 9)
    (h321 : F + H + I + 2 * c ≤ 9)
    (he : e + I + P ≤ 9)
    (hs : a + c + e + 3 * g ≤ 36) :
    a + 2 * c + e + 2 * g + H + B + F + I + C ≤ 35 := by
  have hu : a + c + e + 2 * g ≤ 29 := by omega
  by_cases hi : I = 0
  · omega
  · omega

/-- Local bound C0 = Q + F + C + D <= 36. -/
theorem local_C0_le_36 (a c e g H B F I C D P : Nat)
    (h33 : H + D ≤ 1)
    (h51 : B + C ≤ 1)
    (h42 : F + C + D ≤ 1)
    (h411 : B + F + 2 * a + P ≤ 9)
    (h321 : F + H + I + 2 * c ≤ 9)
    (he : e + I + P ≤ 9)
    (hs : a + c + e + 3 * g ≤ 36) :
    a + 2 * c + e + 2 * g + H + B + 2 * F + I + 2 * C + D ≤ 36 := by
  have hq : a + 2 * c + e + 2 * g + H + B + F + I + C ≤ 35 :=
    local_Q_le_35 a c e g H B F I C D P h33 h51 h42 h411 h321 he hs
  omega

/-- Local bound C1 = Q + B + C <= 36. -/
theorem local_C1_le_36 (a c e g H B F I C D P : Nat)
    (h33 : H + D ≤ 1)
    (h51 : B + C ≤ 1)
    (h42 : F + C + D ≤ 1)
    (h411 : B + F + 2 * a + P ≤ 9)
    (h321 : F + H + I + 2 * c ≤ 9)
    (he : e + I + P ≤ 9)
    (hs : a + c + e + 3 * g ≤ 36) :
    a + 2 * c + e + 2 * g + H + 2 * B + F + I + 2 * C ≤ 36 := by
  have hq : a + 2 * c + e + 2 * g + H + B + F + I + C ≤ 35 :=
    local_Q_le_35 a c e g H B F I C D P h33 h51 h42 h411 h321 he hs
  omega

/-- Local bound L16 <= 40. -/
theorem local_L16_le_40 (a c e g H B F I C D P : Nat)
    (h33 : H + D ≤ 1)
    (h51 : B + C ≤ 1)
    (h42 : F + C + D ≤ 1)
    (h411 : B + F + 2 * a + P ≤ 9)
    (h321 : F + H + I + 2 * c ≤ 9)
    (he : e + I + P ≤ 9)
    (hs : a + c + e + 3 * g ≤ 36) :
    a + 3 * c + e + 2 * g + 2 * H + B + 2 * F + I + C + D ≤ 40 := by
  have hu : a + c + e + 2 * g ≤ 29 := by omega
  by_cases hi : I = 0
  · omega
  · omega

/-- Local bound L17 <= 25. -/
theorem local_L17_le_25 (a c e g H B F I C D P : Nat)
    (h33 : H + D ≤ 1)
    (h51 : B + C ≤ 1)
    (h42 : F + C + D ≤ 1)
    (h411 : B + F + 2 * a + P ≤ 9)
    (h321 : F + H + I + 2 * c ≤ 9)
    (he : e + I + P ≤ 9)
    (hs : a + c + e + 3 * g ≤ 36) :
    a + c + e + g + H + B + F + I + C + D + P ≤ 25 := by
  omega

/-! ## 2. C3 Ordered-Pair Parity & Symmetry Implications (Stage 5) -/

/-- Because H counts 331(3,3) which is symmetric in (i,j), H(9,10) = H(10,9).
    Summing over 2 fixed pairs + 36 size-3 orbits gives R4 = 2*H910 + 3*S,
    forcing H910 % 3 = (2 * (R4 % 3)) % 3. -/
theorem c3_H_symmetry_mod3 (H910 H109 S R4 : Nat)
    (hsym : H910 = H109)
    (hsum : R4 = H910 + H109 + 3 * S) :
    H910 % 3 = (2 * (R4 % 3)) % 3 := by
  omega

/-- C3 ordered-pair slack congruence: for any local linear form with upper bound U
    evaluated across 2 fixed pairs (values L1, L2 <= U) and 36 size-3 orbits (orbit sum S <= 36*U),
    the global slack budget B = 110*U - (L1 + L2 + 3*S) satisfies
    (U - L1) + (U - L2) <= B and (B - (U - L1) - (U - L2)) % 3 = 0. -/
theorem c3_pair_slack_congruence (U L1 L2 S B : Nat)
    (h1 : L1 ≤ U) (h2 : L2 ≤ U) (hS : S ≤ 36 * U)
    (hB : B + (L1 + L2 + 3 * S) = 110 * U) :
    (U - L1) + (U - L2) ≤ B ∧ (B - (U - L1) - (U - L2)) % 3 = 0 := by
  omega

/-! ## 3. Exact Elimination of Profiles 25 and 31 (Stage 6)
    The fixed words of types 6 (4111), 10 (31111), and 12 (22111) form three disjoint
    5-vertex path components P5: (6 — 10 — 12 — 10 — 6).
    Each type-10 fixed word covers 1 fixed shadow of type q=9 (21111),
    each type-12 fixed word covers 2, and no other fixed word touches q=9.
    In profiles 25 and 31: x6 = 131, x10 = 188, x12 = 378, s9 = 1, Fcap[9] = 6. -/

/-- Independent-set inequality on one P5 path (u0 — u1 — u2 — u3 — u4):
    fv6 = u0 + u4, fv10 = u1 + u3, fv12 = u2 satisfy
    fv6 + fv10 <= 2 and fv10 + 2*fv12 <= 2. -/
theorem p5_indep_bounds (u0 u1 u2 u3 u4 : Nat)
    (e01 : u0 + u1 ≤ 1) (e12 : u1 + u2 ≤ 1) (e23 : u2 + u3 ≤ 1) (e34 : u3 + u4 ≤ 1) :
    (u0 + u4) + (u1 + u3) ≤ 2 ∧ (u1 + u3) + 2 * u2 ≤ 2 := by
  omega

/-- Complete elimination of profiles 25 and 31 from the three P5 path inequalities
    and the C3 fixed-shadow slack constraint on shadow type q=9 (21111). -/
theorem profiles_25_31_impossible
    (fv6 fv10 fv12 n6 n10 n12 : Nat)
    -- Sum of the three disjoint P5 component bounds:
    (hp5_a : fv6 + fv10 ≤ 6)
    (hp5_b : fv10 + 2 * fv12 ≤ 6)
    -- C3 word-type decomposition for profiles 25 and 31 (x6=131, x10=188, x12=378):
    (hx6  : fv6  + 3 * n6  = 131)
    (hx10 : fv10 + 3 * n10 = 188)
    (hx12 : fv12 + 3 * n12 = 378)
    -- Fixed-shadow coverage cv9 = fv10 + 2*fv12, Fcap[9] = 6, total shadow slack s9 = 1:
    -- Uncovered fixed shadows ufix9 = 6 - cv9 must satisfy ufix9 <= s9 = 1:
    (hs9  : 6 - (fv10 + 2 * fv12) ≤ 1) :
    False := by
  omega

/-! ## 4. Global M=1769 Slack Budget & Normalizer/Orbit Arithmetic -/

theorem global_1769_budget (x1 s0 s1 s2 s4 s5 s7 s8 s9 s10 s11 s14 s15 s16 s17 : Nat)
    (h : 1680 * 1769 + 300 * x1
         + 1680 * s0 + 300 * s1 + 840 * s2 + 634 * s4 + 94 * s5
         + 576 * s7 + 116 * s8 + 288 * s9 + 240 * s10 + 334 * s11
         + 252 * s14 + 60 * s15 + 97 * s16 + 109 * s17 = 2973960) :
    300 * x1
    + 1680 * s0 + 300 * s1 + 840 * s2 + 634 * s4 + 94 * s5
    + 576 * s7 + 116 * s8 + 288 * s9 + 240 * s10 + 334 * s11
    + 252 * s14 + 60 * s15 + 97 * s16 + 109 * s17 = 2040 := by
  omega

theorem normalizer_and_orbit_totals :
    (6 * 27 * 2 = 324) ∧
    (2 * 324 = 648) ∧
    (2688 + 1920 + 1152 + 1920 + 1152 + 2688 = 11520) ∧
    (264 + 168 + 104 + 168 + 104 + 264 = 1072) := by
  decide

#print axioms local_Q_le_35
#print axioms local_C0_le_36
#print axioms local_C1_le_36
#print axioms local_L16_le_40
#print axioms local_L17_le_25
#print axioms c3_H_symmetry_mod3
#print axioms c3_pair_slack_congruence
#print axioms p5_indep_bounds
#print axioms profiles_25_31_impossible
#print axioms global_1769_budget
#print axioms normalizer_and_orbit_totals

end RefereeC3Audit
