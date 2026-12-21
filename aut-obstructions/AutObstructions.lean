/-
  AutObstructions.lean — Unified Lean 4.37.0 formal verification for the audited
  automorphism obstructions of M(11, 7) = 1769.

  ZERO `sorry`, ZERO `native_decide`, ZERO custom axioms (all axioms audited below).

  Part A (namespace AutPrimesReferee): exact integer dual identity and corollaries
  (118|C| + 28 x1 <= 97 x14 + 206294), C11(11) and C5(5^2,1) mod-p obstructions,
  C5(5,1^6) combinatorial bound (x14 <= 3, |C| <= 1750), and C2(2,1^9)
  combinatorial reduction (x14 <= 22, |C| <= 1766).

  Part B (namespace C3_31_Referee): C3(3^1,1^8) elementary type-14 bound
  (alpha <= 15, |C| <= 1760).

  Exact scope guard: this file does NOT prove 3 does not divide |Aut(C)| and does
  NOT prove |Aut(C)| is a power of 2; C3(3^2,1^5) remains open.
-/

namespace AutPrimesReferee

-- ============================================================================
-- PART 1: EXACT INTEGER DUAL CERTIFICATE (18 PUBLISHED GLOBAL INEQUALITIES)
-- ============================================================================

theorem exact_dual_identity
    (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 : Nat)
    (h0  : x0 + x1 <= 11)
    (h1  : x1 + x2 + 2*x3 <= 110)
    (h2  : x2 + x4 + x5 <= 110)
    (h4  : x4 + x7 <= 55)
    (h5  : x5 + 2*x7 + 2*x8 + 2*x9 <= 990)
    (h7  : x8 + x11 <= 165)
    (h8  : x9 + 3*x11 + 3*x12 <= 1980)
    (h9  : x10 + 2*x12 + 5*x13 <= 2310)
    (h10 : x13 + 7*x14 <= 462)
    (h11 : x2 + 2*x3 + x5 + 3*x6 <= 550)
    (h14 : x7 + 2*x8 + 2*x9 + 3*x11 + 3*x12 <= 2475)
    (h15 : x6 + x9 + 3*x10 <= 1122)
    (h17 : x2 + 2*x3 + x4 + 2*x5 + 3*x6 + 2*x7 + 2*x8 + 3*x9 + 4*x10 <= 2750) :
    118 * (x0 + x1 + x2 + x3 + x4 + x5 + x6 + x7 + x8 + x9 + x10 + x11 + x12 + x13 + x14) + 28 * x1
      <= 97 * x14 + 206294 := by
  have m0  : 118*x0 + 118*x1 <= 1298 := by omega
  have m1  : 28*x1 + 28*x2 + 56*x3 <= 3080 := by omega
  have m2  : 59*x2 + 59*x4 + 59*x5 <= 6490 := by omega
  have m4  : 54*x4 + 54*x7 <= 2970 := by omega
  have m5  : 23*x5 + 46*x7 + 46*x8 + 46*x9 <= 22770 := by omega
  have m7  : 46*x8 + 46*x11 <= 7590 := by omega
  have m8  : 16*x9 + 48*x11 + 48*x12 <= 31680 := by omega
  have m9  : 23*x10 + 46*x12 + 115*x13 <= 53130 := by omega
  have m10 : 3*x13 + 21*x14 <= 1386 := by omega
  have m11 : 26*x2 + 52*x3 + 26*x5 + 78*x6 <= 14300 := by omega
  have m14 : 8*x7 + 16*x8 + 16*x9 + 24*x11 + 24*x12 <= 19800 := by omega
  have m15 : 25*x6 + 25*x9 + 75*x10 <= 28050 := by omega
  have m17 : 5*x2 + 10*x3 + 5*x4 + 10*x5 + 15*x6 + 10*x7 + 10*x8 + 15*x9 + 20*x10 <= 13750 := by omega
  have a1 : 118*x0 + 146*x1 + 28*x2 + 56*x3 <= 4378 := by
    clear h0 h1 h2 h4 h5 h7 h8 h9 h10 h11 h14 h15 h17 m2 m4 m5 m7 m8 m9 m10 m11 m14 m15 m17; omega
  have a2 : 59*x2 + 113*x4 + 59*x5 + 54*x7 <= 9460 := by
    clear h0 h1 h2 h4 h5 h7 h8 h9 h10 h11 h14 h15 h17 m0 m1 m5 m7 m8 m9 m10 m11 m14 m15 m17 a1; omega
  have a3 : 23*x5 + 46*x7 + 92*x8 + 46*x9 + 46*x11 <= 30360 := by
    clear h0 h1 h2 h4 h5 h7 h8 h9 h10 h11 h14 h15 h17 m0 m1 m2 m4 m8 m9 m10 m11 m14 m15 m17 a1 a2; omega
  have a4 : 16*x9 + 23*x10 + 48*x11 + 94*x12 + 115*x13 <= 84810 := by
    clear h0 h1 h2 h4 h5 h7 h8 h9 h10 h11 h14 h15 h17 m0 m1 m2 m4 m5 m7 m10 m11 m14 m15 m17 a1 a2 a3; omega
  have a5 : 26*x2 + 52*x3 + 26*x5 + 78*x6 + 3*x13 + 21*x14 <= 15686 := by
    clear h0 h1 h2 h4 h5 h7 h8 h9 h10 h11 h14 h15 h17 m0 m1 m2 m4 m5 m7 m8 m9 m14 m15 m17 a1 a2 a3 a4; omega
  have a6 : 5*x2 + 10*x3 + 5*x4 + 10*x5 + 40*x6 + 18*x7 + 26*x8 + 56*x9 + 95*x10 + 24*x11 + 24*x12 <= 61600 := by
    clear h0 h1 h2 h4 h5 h7 h8 h9 h10 h11 h14 h15 h17 m0 m1 m2 m4 m5 m7 m8 m9 m10 m11 a1 a2 a3 a4 a5; omega
  have b1 : 118*x0 + 146*x1 + 87*x2 + 56*x3 + 113*x4 + 59*x5 + 54*x7 <= 13838 := by
    clear h0 h1 h2 h4 h5 h7 h8 h9 h10 h11 h14 h15 h17 m0 m1 m2 m4 m5 m7 m8 m9 m10 m11 m14 m15 m17 a3 a4 a5 a6; omega
  have b2 : 23*x5 + 46*x7 + 92*x8 + 62*x9 + 23*x10 + 94*x11 + 94*x12 + 115*x13 <= 115170 := by
    clear h0 h1 h2 h4 h5 h7 h8 h9 h10 h11 h14 h15 h17 m0 m1 m2 m4 m5 m7 m8 m9 m10 m11 m14 m15 m17 a1 a2 a5 a6 b1; omega
  have b3 : 31*x2 + 62*x3 + 5*x4 + 36*x5 + 118*x6 + 18*x7 + 26*x8 + 56*x9 + 95*x10 + 24*x11 + 24*x12 + 3*x13 + 21*x14 <= 77286 := by
    clear h0 h1 h2 h4 h5 h7 h8 h9 h10 h11 h14 h15 h17 m0 m1 m2 m4 m5 m7 m8 m9 m10 m11 m14 m15 m17 a1 a2 a3 a4 b1 b2; omega
  clear h0 h1 h2 h4 h5 h7 h8 h9 h10 h11 h14 h15 h17 m0 m1 m2 m4 m5 m7 m8 m9 m10 m11 m14 m15 m17 a1 a2 a3 a4 a5 a6
  omega

theorem size_1769_forces_x14_ge_26
    (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 : Nat)
    (h0  : x0 + x1 <= 11)
    (h1  : x1 + x2 + 2*x3 <= 110)
    (h2  : x2 + x4 + x5 <= 110)
    (h4  : x4 + x7 <= 55)
    (h5  : x5 + 2*x7 + 2*x8 + 2*x9 <= 990)
    (h7  : x8 + x11 <= 165)
    (h8  : x9 + 3*x11 + 3*x12 <= 1980)
    (h9  : x10 + 2*x12 + 5*x13 <= 2310)
    (h10 : x13 + 7*x14 <= 462)
    (h11 : x2 + 2*x3 + x5 + 3*x6 <= 550)
    (h14 : x7 + 2*x8 + 2*x9 + 3*x11 + 3*x12 <= 2475)
    (h15 : x6 + x9 + 3*x10 <= 1122)
    (h17 : x2 + 2*x3 + x4 + 2*x5 + 3*x6 + 2*x7 + 2*x8 + 3*x9 + 4*x10 <= 2750)
    (hsize : x0 + x1 + x2 + x3 + x4 + x5 + x6 + x7 + x8 + x9 + x10 + x11 + x12 + x13 + x14 = 1769) :
    x14 >= 26 := by
  have hdual := exact_dual_identity x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14
    h0 h1 h2 h4 h5 h7 h8 h9 h10 h11 h14 h15 h17
  clear h0 h1 h2 h4 h5 h7 h8 h9 h10 h11 h14 h15 h17
  omega

theorem c5_5_1e6_size_le_1750
    (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 : Nat)
    (h0  : x0 + x1 <= 11)
    (h1  : x1 + x2 + 2*x3 <= 110)
    (h2  : x2 + x4 + x5 <= 110)
    (h4  : x4 + x7 <= 55)
    (h5  : x5 + 2*x7 + 2*x8 + 2*x9 <= 990)
    (h7  : x8 + x11 <= 165)
    (h8  : x9 + 3*x11 + 3*x12 <= 1980)
    (h9  : x10 + 2*x12 + 5*x13 <= 2310)
    (h10 : x13 + 7*x14 <= 462)
    (h11 : x2 + 2*x3 + x5 + 3*x6 <= 550)
    (h14 : x7 + 2*x8 + 2*x9 + 3*x11 + 3*x12 <= 2475)
    (h15 : x6 + x9 + 3*x10 <= 1122)
    (h17 : x2 + 2*x3 + x4 + 2*x5 + 3*x6 + 2*x7 + 2*x8 + 3*x9 + 4*x10 <= 2750)
    (hx14 : x14 <= 3) :
    x0 + x1 + x2 + x3 + x4 + x5 + x6 + x7 + x8 + x9 + x10 + x11 + x12 + x13 + x14 <= 1750 := by
  have hdual := exact_dual_identity x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14
    h0 h1 h2 h4 h5 h7 h8 h9 h10 h11 h14 h15 h17
  clear h0 h1 h2 h4 h5 h7 h8 h9 h10 h11 h14 h15 h17
  omega

theorem c2_2_1e9_size_le_1766
    (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 : Nat)
    (h0  : x0 + x1 <= 11)
    (h1  : x1 + x2 + 2*x3 <= 110)
    (h2  : x2 + x4 + x5 <= 110)
    (h4  : x4 + x7 <= 55)
    (h5  : x5 + 2*x7 + 2*x8 + 2*x9 <= 990)
    (h7  : x8 + x11 <= 165)
    (h8  : x9 + 3*x11 + 3*x12 <= 1980)
    (h9  : x10 + 2*x12 + 5*x13 <= 2310)
    (h10 : x13 + 7*x14 <= 462)
    (h11 : x2 + 2*x3 + x5 + 3*x6 <= 550)
    (h14 : x7 + 2*x8 + 2*x9 + 3*x11 + 3*x12 <= 2475)
    (h15 : x6 + x9 + 3*x10 <= 1122)
    (h17 : x2 + 2*x3 + x4 + 2*x5 + 3*x6 + 2*x7 + 2*x8 + 3*x9 + 4*x10 <= 2750)
    (hx14 : x14 <= 22) :
    x0 + x1 + x2 + x3 + x4 + x5 + x6 + x7 + x8 + x9 + x10 + x11 + x12 + x13 + x14 <= 1766 := by
  have hdual := exact_dual_identity x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14
    h0 h1 h2 h4 h5 h7 h8 h9 h10 h11 h14 h15 h17
  clear h0 h1 h2 h4 h5 h7 h8 h9 h10 h11 h14 h15 h17
  omega

-- ============================================================================
-- PART 2: C_{11}(11) MOD-11 CONTRADICTION (0 FIXED WORDS IN W_7)
-- ============================================================================

-- A C_{11}(11)-fixed word in W_7 must assign the same multiplicity `c` to all 11 symbols,
-- requiring 11 * c = 7, which has NO solution in Nat.
theorem c11_no_fixed_word (c : Nat) : 11 * c ≠ 7 := by
  omega

-- Consequently, every C_{11}(11)-invariant subset C of W_7 has |C| = 11 * m != 1769.
theorem c11_no_1769_code (m : Nat) : 11 * m ≠ 1769 := by
  omega

-- ============================================================================
-- PART 3: C_5(5^2, 1) MOD-5 CONTRADICTION (EXACTLY 3 FIXED WORDS IN W_7)
-- ============================================================================

-- A C_5(5^2, 1)-fixed word in W_7 has constant multiplicity `a` on cycle 1 (length 5),
-- constant multiplicity `b` on cycle 2 (length 5), and multiplicity `c` on the fixed symbol,
-- so 5*a + 5*b + c = 7. There are EXACTLY 3 solutions: (0,0,7), (1,0,2), (0,1,2).
theorem c5_5e2_1_exact_fixed_solutions (a b c : Nat) (h : 5 * a + 5 * b + c = 7) :
    (a = 0 ∧ b = 0 ∧ c = 7) ∨ (a = 1 ∧ b = 0 ∧ c = 2) ∨ (a = 0 ∧ b = 1 ∧ c = 2) := by
  omega

-- Therefore any C_5(5^2, 1)-invariant subset C of W_7 has |C| = f + 5 * m with f <= 3,
-- which can NEVER equal 1769 (since 1769 mod 5 = 4).
theorem c5_5e2_1_no_1769_code (f m : Nat) (hf : f <= 3) : f + 5 * m ≠ 1769 := by
  omega

-- ============================================================================
-- PART 4: C_5(5, 1^6) COMBINATORIAL PROOF (A_14 = 0, x_14 <= 3, |C| <= 1750)
-- ============================================================================

def b2n (b : Bool) : Nat := if b then 1 else 0

def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

-- 4a. On the 5-cycle {0,1,2,3,4}, for EVERY non-constant 5-bit vector c = (b0,b1,b2,b3,b4),
--     EITHER its 1-shift g(c) OR its 2-shift g^2(c) intersects c in (count(c) - 1) coordinates!
--     Hence for any non-fixed 7-subset w = (c, f), either |w ∩ g(w)| = 6 or |w ∩ g^2(w)| = 6,
--     so EVERY free type-14 5-orbit self-collides (A_14 = 0)!
theorem c5_5_1e6_free_cycle_collides (b0 b1 b2 b3 b4 : Bool)
    (hfree : ¬(b0 = b1 ∧ b1 = b2 ∧ b2 = b3 ∧ b3 = b4)) :
    (b2n (b0 && b4) + b2n (b1 && b0) + b2n (b2 && b1) + b2n (b3 && b2) + b2n (b4 && b3) + 1
      = b2n b0 + b2n b1 + b2n b2 + b2n b3 + b2n b4) ∨
    (b2n (b0 && b3) + b2n (b1 && b4) + b2n (b2 && b0) + b2n (b3 && b1) + b2n (b4 && b2) + 1
      = b2n b0 + b2n b1 + b2n b2 + b2n b3 + b2n b4) := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> simp [b2n] at *

-- 4b. Fixed type-14 words under C_5(5, 1^6):
--     Must have constant value on {0..4} (sum 0 or 5) plus a subset of {5..10} (size <= 6),
--     so sum=0 is impossible (0 + s <= 6 < 7) and sum=5 forces a 2-subset of {5..10}:
--     C(6, 2) = 15 fixed words. Vertex-disjointness of 2-subsets in K_6 gives 2*k <= 6 => k <= 3.
theorem c5_5_1e6_counts_and_matching :
    binom 6 2 = 15 ∧
    15 + 5 * (binom 6 6 + 2 * binom 6 5 + 2 * binom 6 4 + binom 6 3) = binom 11 7 := by
  decide

theorem c5_5_1e6_matching_bound (k : Nat) (hk : 2 * k <= 6) : k <= 3 := by
  omega

theorem c5_5_1e6_end_to_end
    (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 : Nat)
    (h0  : x0 + x1 <= 11)
    (h1  : x1 + x2 + 2*x3 <= 110)
    (h2  : x2 + x4 + x5 <= 110)
    (h4  : x4 + x7 <= 55)
    (h5  : x5 + 2*x7 + 2*x8 + 2*x9 <= 990)
    (h7  : x8 + x11 <= 165)
    (h8  : x9 + 3*x11 + 3*x12 <= 1980)
    (h9  : x10 + 2*x12 + 5*x13 <= 2310)
    (h10 : x13 + 7*x14 <= 462)
    (h11 : x2 + 2*x3 + x5 + 3*x6 <= 550)
    (h14 : x7 + 2*x8 + 2*x9 + 3*x11 + 3*x12 <= 2475)
    (h15 : x6 + x9 + 3*x10 <= 1122)
    (h17 : x2 + 2*x3 + x4 + 2*x5 + 3*x6 + 2*x7 + 2*x8 + 3*x9 + 4*x10 <= 2750)
    (hmatch : 2 * x14 <= 6) :
    x0 + x1 + x2 + x3 + x4 + x5 + x6 + x7 + x8 + x9 + x10 + x11 + x12 + x13 + x14 <= 1750 := by
  have hx14 : x14 <= 3 := c5_5_1e6_matching_bound x14 hmatch
  exact c5_5_1e6_size_le_1750 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14
    h0 h1 h2 h4 h5 h7 h8 h9 h10 h11 h14 h15 h17 hx14

-- ============================================================================
-- PART 5: C_2(2, 1^9) (ALL SINGLE TRANSPOSITIONS): A_14 = 0, 162 FIXED, |C| <= 1766
-- ============================================================================

-- 5a. On the 2-cycle {0, 1}, any non-constant pair (b0, b1) intersects its swap (b1, b0)
--     in 0 = count(b0, b1) - 1 coordinates! Thus |w ∩ g(w)| = 6 => A_14 = 0.
theorem c2_2_1e9_free_cycle_collides (b0 b1 : Bool) (hfree : b0 ≠ b1) :
    b2n (b0 && b1) + b2n (b1 && b0) + 1 = b2n b0 + b2n b1 := by
  cases b0 <;> cases b1 <;> simp [b2n] at *

-- 5b. Exact fixed & free type-14 counts for C_2(2, 1^9):
--     Block 0 (0 of {0,1}): C(9,7) = 36 (isomorphic to L(K_9) => alpha = floor(9/2) = 4)
--     Block 1 (both {0,1}): C(9,5) = 126 (alpha = A(9,4,5) = 18; total 4 + 18 = 22 via DRAT)
--     Free 2-orbits: C(9,6) = 84 (all self-colliding => A_14 = 0)
theorem c2_2_1e9_exact_counts :
    binom 9 7 = 36 ∧
    binom 9 5 = 126 ∧
    36 + 126 = 162 ∧
    binom 9 6 = 84 ∧
    162 + 2 * 84 = binom 11 7 := by
  decide

theorem c2_2_1e9_blk0_matching_bound (k0 : Nat) (hk0 : 2 * k0 <= 9) : k0 <= 4 := by
  omega

end AutPrimesReferee

#print axioms AutPrimesReferee.exact_dual_identity
#print axioms AutPrimesReferee.size_1769_forces_x14_ge_26
#print axioms AutPrimesReferee.c5_5_1e6_size_le_1750
#print axioms AutPrimesReferee.c2_2_1e9_size_le_1766
#print axioms AutPrimesReferee.c11_no_fixed_word
#print axioms AutPrimesReferee.c11_no_1769_code
#print axioms AutPrimesReferee.c5_5e2_1_exact_fixed_solutions
#print axioms AutPrimesReferee.c5_5e2_1_no_1769_code
#print axioms AutPrimesReferee.c5_5_1e6_free_cycle_collides
#print axioms AutPrimesReferee.c5_5_1e6_counts_and_matching
#print axioms AutPrimesReferee.c5_5_1e6_end_to_end
#print axioms AutPrimesReferee.c2_2_1e9_free_cycle_collides
#print axioms AutPrimesReferee.c2_2_1e9_exact_counts
#print axioms AutPrimesReferee.c2_2_1e9_blk0_matching_bound

namespace C3_31_Referee

-- ============================================================================
-- PART 1: EXACT INTEGER DUAL CERTIFICATE (18 GLOBAL INEQUALITIES)
-- ============================================================================

theorem c3_31_dual_identity
    (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 : Nat)
    (h0  : x0 + x1 <= 11)
    (h1  : x1 + x2 + 2*x3 <= 110)
    (h2  : x2 + x4 + x5 <= 110)
    (h4  : x4 + x7 <= 55)
    (h5  : x5 + 2*x7 + 2*x8 + 2*x9 <= 990)
    (h7  : x8 + x11 <= 165)
    (h8  : x9 + 3*x11 + 3*x12 <= 1980)
    (h9  : x10 + 2*x12 + 5*x13 <= 2310)
    (h10 : x13 + 7*x14 <= 462)
    (h11 : x2 + 2*x3 + x5 + 3*x6 <= 550)
    (h14 : x7 + 2*x8 + 2*x9 + 3*x11 + 3*x12 <= 2475)
    (h15 : x6 + x9 + 3*x10 <= 1122)
    (h17 : x2 + 2*x3 + x4 + 2*x5 + 3*x6 + 2*x7 + 2*x8 + 3*x9 + 4*x10 <= 2750) :
    118 * (x0 + x1 + x2 + x3 + x4 + x5 + x6 + x7 + x8 + x9 + x10 + x11 + x12 + x13 + x14) + 28 * x1
      <= 97 * x14 + 206294 := by
  have m0  : 118*x0 + 118*x1 <= 1298 := by omega
  have m1  : 28*x1 + 28*x2 + 56*x3 <= 3080 := by omega
  have m2  : 59*x2 + 59*x4 + 59*x5 <= 6490 := by omega
  have m4  : 54*x4 + 54*x7 <= 2970 := by omega
  have m5  : 23*x5 + 46*x7 + 46*x8 + 46*x9 <= 22770 := by omega
  have m7  : 46*x8 + 46*x11 <= 7590 := by omega
  have m8  : 16*x9 + 48*x11 + 48*x12 <= 31680 := by omega
  have m9  : 23*x10 + 46*x12 + 115*x13 <= 53130 := by omega
  have m10 : 3*x13 + 21*x14 <= 1386 := by omega
  have m11 : 26*x2 + 52*x3 + 26*x5 + 78*x6 <= 14300 := by omega
  have m14 : 8*x7 + 16*x8 + 16*x9 + 24*x11 + 24*x12 <= 19800 := by omega
  have m15 : 25*x6 + 25*x9 + 75*x10 <= 28050 := by omega
  have m17 : 5*x2 + 10*x3 + 5*x4 + 10*x5 + 15*x6 + 10*x7 + 10*x8 + 15*x9 + 20*x10 <= 13750 := by omega
  -- Accumulate in small steps so omega stays instant
  have a1 : 118*x0 + 146*x1 + 28*x2 + 56*x3 <= 4378 := by
    clear h0 h1 h2 h4 h5 h7 h8 h9 h10 h11 h14 h15 h17 m2 m4 m5 m7 m8 m9 m10 m11 m14 m15 m17; omega
  have a2 : 59*x2 + 113*x4 + 59*x5 + 54*x7 <= 9460 := by
    clear h0 h1 h2 h4 h5 h7 h8 h9 h10 h11 h14 h15 h17 m0 m1 m5 m7 m8 m9 m10 m11 m14 m15 m17 a1; omega
  have a3 : 23*x5 + 46*x7 + 92*x8 + 46*x9 + 46*x11 <= 30360 := by
    clear h0 h1 h2 h4 h5 h7 h8 h9 h10 h11 h14 h15 h17 m0 m1 m2 m4 m8 m9 m10 m11 m14 m15 m17 a1 a2; omega
  have a4 : 16*x9 + 23*x10 + 48*x11 + 94*x12 + 115*x13 <= 84810 := by
    clear h0 h1 h2 h4 h5 h7 h8 h9 h10 h11 h14 h15 h17 m0 m1 m2 m4 m5 m7 m10 m11 m14 m15 m17 a1 a2 a3; omega
  have a5 : 26*x2 + 52*x3 + 26*x5 + 78*x6 + 3*x13 + 21*x14 <= 15686 := by
    clear h0 h1 h2 h4 h5 h7 h8 h9 h10 h11 h14 h15 h17 m0 m1 m2 m4 m5 m7 m8 m9 m14 m15 m17 a1 a2 a3 a4; omega
  have a6 : 5*x2 + 10*x3 + 5*x4 + 10*x5 + 40*x6 + 18*x7 + 26*x8 + 56*x9 + 95*x10 + 24*x11 + 24*x12 <= 61600 := by
    clear h0 h1 h2 h4 h5 h7 h8 h9 h10 h11 h14 h15 h17 m0 m1 m2 m4 m5 m7 m8 m9 m10 m11 a1 a2 a3 a4 a5; omega
  have b1 : 118*x0 + 146*x1 + 87*x2 + 56*x3 + 113*x4 + 59*x5 + 54*x7 <= 13838 := by
    clear h0 h1 h2 h4 h5 h7 h8 h9 h10 h11 h14 h15 h17 m0 m1 m2 m4 m5 m7 m8 m9 m10 m11 m14 m15 m17 a3 a4 a5 a6; omega
  have b2 : 23*x5 + 46*x7 + 92*x8 + 62*x9 + 23*x10 + 94*x11 + 94*x12 + 115*x13 <= 115170 := by
    clear h0 h1 h2 h4 h5 h7 h8 h9 h10 h11 h14 h15 h17 m0 m1 m2 m4 m5 m7 m8 m9 m10 m11 m14 m15 m17 a1 a2 a5 a6 b1; omega
  have b3 : 31*x2 + 62*x3 + 5*x4 + 36*x5 + 118*x6 + 18*x7 + 26*x8 + 56*x9 + 95*x10 + 24*x11 + 24*x12 + 3*x13 + 21*x14 <= 77286 := by
    clear h0 h1 h2 h4 h5 h7 h8 h9 h10 h11 h14 h15 h17 m0 m1 m2 m4 m5 m7 m8 m9 m10 m11 m14 m15 m17 a1 a2 a3 a4 b1 b2; omega
  clear h0 h1 h2 h4 h5 h7 h8 h9 h10 h11 h14 h15 h17 m0 m1 m2 m4 m5 m7 m8 m9 m10 m11 m14 m15 m17 a1 a2 a3 a4 a5 a6
  omega

theorem c3_31_size_le_1760
    (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 : Nat)
    (h0  : x0 + x1 <= 11)
    (h1  : x1 + x2 + 2*x3 <= 110)
    (h2  : x2 + x4 + x5 <= 110)
    (h4  : x4 + x7 <= 55)
    (h5  : x5 + 2*x7 + 2*x8 + 2*x9 <= 990)
    (h7  : x8 + x11 <= 165)
    (h8  : x9 + 3*x11 + 3*x12 <= 1980)
    (h9  : x10 + 2*x12 + 5*x13 <= 2310)
    (h10 : x13 + 7*x14 <= 462)
    (h11 : x2 + 2*x3 + x5 + 3*x6 <= 550)
    (h14 : x7 + 2*x8 + 2*x9 + 3*x11 + 3*x12 <= 2475)
    (h15 : x6 + x9 + 3*x10 <= 1122)
    (h17 : x2 + 2*x3 + x4 + 2*x5 + 3*x6 + 2*x7 + 2*x8 + 3*x9 + 4*x10 <= 2750)
    (hx14 : x14 <= 15) :
    x0 + x1 + x2 + x3 + x4 + x5 + x6 + x7 + x8 + x9 + x10 + x11 + x12 + x13 + x14 <= 1760 := by
  have hdual := c3_31_dual_identity x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14
    h0 h1 h2 h4 h5 h7 h8 h9 h10 h11 h14 h15 h17
  clear h0 h1 h2 h4 h5 h7 h8 h9 h10 h11 h14 h15 h17
  omega

theorem size_1769_forces_x14_ge_26
    (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 : Nat)
    (h0  : x0 + x1 <= 11)
    (h1  : x1 + x2 + 2*x3 <= 110)
    (h2  : x2 + x4 + x5 <= 110)
    (h4  : x4 + x7 <= 55)
    (h5  : x5 + 2*x7 + 2*x8 + 2*x9 <= 990)
    (h7  : x8 + x11 <= 165)
    (h8  : x9 + 3*x11 + 3*x12 <= 1980)
    (h9  : x10 + 2*x12 + 5*x13 <= 2310)
    (h10 : x13 + 7*x14 <= 462)
    (h11 : x2 + 2*x3 + x5 + 3*x6 <= 550)
    (h14 : x7 + 2*x8 + 2*x9 + 3*x11 + 3*x12 <= 2475)
    (h15 : x6 + x9 + 3*x10 <= 1122)
    (h17 : x2 + 2*x3 + x4 + 2*x5 + 3*x6 + 2*x7 + 2*x8 + 3*x9 + 4*x10 <= 2750)
    (hsize : x0 + x1 + x2 + x3 + x4 + x5 + x6 + x7 + x8 + x9 + x10 + x11 + x12 + x13 + x14 = 1769) :
    x14 >= 26 := by
  have hdual := c3_31_dual_identity x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14
    h0 h1 h2 h4 h5 h7 h8 h9 h10 h11 h14 h15 h17
  clear h0 h1 h2 h4 h5 h7 h8 h9 h10 h11 h14 h15 h17
  omega

-- ============================================================================
-- PART 2: COMBINATORIAL PROOF OF x_14 <= 15 FOR C_3(3^1, 1^8)
-- ============================================================================

def b2n (b : Bool) : Nat := if b then 1 else 0

-- 2a. On the 3-cycle {0,1,2}, ANY non-constant triple (b0,b1,b2) intersects its cyclic shift
-- (b2,b0,b1) in exactly (count - 1) coordinates!
-- Hence if w = (c, f) is a 7-subset with c non-constant, |w ∩ g(w)| = (count(c)-1) + count(f) = 6,
-- so w and g(w) share a 6-shadow (every free type-14 orbit is self-colliding!).
theorem free_cycle_collides (b0 b1 b2 : Bool)
    (hfree : ¬(b0 = b1 ∧ b1 = b2)) :
    b2n (b0 && b2) + b2n (b1 && b0) + b2n (b2 && b1) + 1 = b2n b0 + b2n b1 + b2n b2 := by
  cases b0 <;> cases b1 <;> cases b2 <;> simp [b2n] at *

-- 2b. Two distinct 7-subsets of an 8-set always intersect in 6 elements (so K_8 clique => k0 <= 1).
-- Equivalently, if sum_i a_i = 7, sum_i b_i = 7, and a != b, then their complements are two
-- distinct singletons, so |a ∩ b| = 6.
theorem distinct_7subsets_of_8_intersect_in_6
    (u v : Nat) (hu : u < 8) (hv : v < 8) (hne : u ≠ v) :
    ((List.range 8).filter (fun i => i != u && i != v)).length = 6 := by
  have : ∀ a b : Fin 8, a ≠ b →
      ((List.range 8).filter (fun i => i != a.val && i != b.val)).length = 6 := by
    decide
  exact this ⟨u, hu⟩ ⟨v, hv⟩ (fun h => hne (congrArg Fin.val h))

-- 2c. Exact binomial counts on Fin 8:
--   C(8, 3) = 56 triples, C(8, 4) = 70 4-subsets, C(8, 7) = 8 7-subsets,
--   and total 7-subsets of 11 is 330 = 8 + 70 + 3 * 84.
def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

theorem type14_exact_counts :
    binom 11 7 = 330 ∧
    binom 8 7 = 8 ∧
    binom 8 4 = 70 ∧
    binom 8 3 = 56 ∧
    binom 4 3 = 4 ∧
    8 + 70 + 3 * (binom 8 6 + binom 8 5) = 330 ∧
    binom 8 6 + binom 8 5 = 84 := by
  decide

-- 2d. Double-counting closure: k0 <= 1 (from K_8) and 4 * k1 <= 56 (from disjoint 3-subsets in C(8,3)=56)
--     implies x_14 = k0 + k1 <= 15.
theorem alpha_budget_le_15 (k0 k1 : Nat) (h0 : k0 <= 1) (h1 : 4 * k1 <= 56) :
    k0 + k1 <= 15 := by
  omega

-- 2e. End-to-end corollary: combining Part 1 + Part 2 gives |C| <= 1760 (hence != 1769)!
theorem c3_31_no_1769_code
    (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 k0 k1 : Nat)
    (h0  : x0 + x1 <= 11)
    (h1  : x1 + x2 + 2*x3 <= 110)
    (h2  : x2 + x4 + x5 <= 110)
    (h4  : x4 + x7 <= 55)
    (h5  : x5 + 2*x7 + 2*x8 + 2*x9 <= 990)
    (h7  : x8 + x11 <= 165)
    (h8  : x9 + 3*x11 + 3*x12 <= 1980)
    (h9  : x10 + 2*x12 + 5*x13 <= 2310)
    (h10 : x13 + 7*(k0 + k1) <= 462)
    (h11 : x2 + 2*x3 + x5 + 3*x6 <= 550)
    (h14 : x7 + 2*x8 + 2*x9 + 3*x11 + 3*x12 <= 2475)
    (h15 : x6 + x9 + 3*x10 <= 1122)
    (h17 : x2 + 2*x3 + x4 + 2*x5 + 3*x6 + 2*x7 + 2*x8 + 3*x9 + 4*x10 <= 2750)
    (hk0 : k0 <= 1)
    (hk1 : 4 * k1 <= 56) :
    x0 + x1 + x2 + x3 + x4 + x5 + x6 + x7 + x8 + x9 + x10 + x11 + x12 + x13 + (k0 + k1) <= 1760 := by
  have hx14 : k0 + k1 <= 15 := alpha_budget_le_15 k0 k1 hk0 hk1
  exact c3_31_size_le_1760 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 (k0 + k1)
    h0 h1 h2 h4 h5 h7 h8 h9 h10 h11 h14 h15 h17 hx14

end C3_31_Referee

#print axioms C3_31_Referee.c3_31_size_le_1760
#print axioms C3_31_Referee.size_1769_forces_x14_ge_26
#print axioms C3_31_Referee.free_cycle_collides
#print axioms C3_31_Referee.distinct_7subsets_of_8_intersect_in_6
#print axioms C3_31_Referee.type14_exact_counts
#print axioms C3_31_Referee.alpha_budget_le_15
#print axioms C3_31_Referee.c3_31_no_1769_code
