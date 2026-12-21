import Std
set_option maxHeartbeats 5000000

/-- Weighted combination of the positive-weight rows proves M <= 1770. -/
theorem finalBound (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 : Nat)
 (h0 : 1*x0 + 1*x1 ≤ 11)
 (h1 : 1*x1 + 1*x2 + 2*x3 ≤ 110)
 (h2 : 1*x2 + 1*x4 + 1*x5 ≤ 110)
 (h4 : 1*x4 + 1*x7 ≤ 55)
 (h5 : 1*x5 + 2*x7 + 2*x8 + 2*x9 ≤ 990)
 (h7 : 1*x8 + 1*x11 ≤ 165)
 (h8 : 1*x9 + 3*x11 + 3*x12 ≤ 1980)
 (h9 : 1*x10 + 2*x12 + 5*x13 ≤ 2310)
 (h10 : 1*x13 + 7*x14 ≤ 462)
 (h11 : 1*x2 + 2*x3 + 1*x5 + 3*x6 ≤ 550)
 (h14 : 1*x7 + 2*x8 + 2*x9 + 3*x11 + 3*x12 ≤ 2475)
 (h15 : 1*x6 + 1*x9 + 3*x10 ≤ 1122)
 (h16 : 1*x2 + 2*x3 + 1*x4 + 2*x5 + 3*x6 + 4*x7 + 2*x8 + 5*x9 + 8*x10 ≤ 4400)
 (h17 : 1*x2 + 2*x3 + 1*x4 + 2*x5 + 3*x6 + 2*x7 + 2*x8 + 3*x9 + 4*x10 ≤ 2750)
 : 1*x0 + 1*x1 + 1*x2 + 1*x3 + 1*x4 + 1*x5 + 1*x6 + 1*x7 + 1*x8 + 1*x9 + 1*x10 + 1*x11 + 1*x12 + 1*x13 + 1*x14 ≤ 1770 := by
 grind
#print axioms finalBound
