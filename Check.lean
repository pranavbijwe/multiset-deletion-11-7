import Std
theorem pairBound (a c e g : Nat) (ha : 2*a ≤ 9) (hc : 2*c ≤ 9)
    (he : e ≤ 9) (hs : a+c+e+3*g ≤ 36) : a+c+e+2*g ≤ 29 := by
  by_cases h : g ≤ 6 <;> omega

theorem symbolBound (g j k : Nat) (hs : g+j+4*k ≤ 120)
    (hp : 3*g+3*j+8*k ≤ 290) : g+j+3*k ≤ 102 := by
  by_cases h : k ≤ 17 <;> omega

theorem bound (a b c d e f g h i j k l m n o : Nat)
    (r0 : a + b ≤ 11)
    (r1 : b + c + 2*d ≤ 110)
    (r2 : c + e + f ≤ 110)
    (r4 : e + h ≤ 55)
    (r5 : f + 2*h + 2*i + 2*j ≤ 990)
    (r6 : g + j + 4*k ≤ 1320)
    (r7 : i + l ≤ 165)
    (r9 : k + 2*m + 5*n ≤ 2310)
    (r10 : n + 7*o ≤ 462)
    (r11 : c + 2*d + f + 3*g ≤ 550)
    (r12 : e + f + 2*h + j ≤ 550)
    (r14 : h + 2*i + 2*j + 3*l + 3*m ≤ 2475)
    (r15 : g + j + 3*k ≤ 1122)
    : a + b + c + d + e + f + g + h + i + j + k + l + m + n + o ≤ 1772 := by
  have h0 := Nat.mul_le_mul_left 210 r0
  have h1 := Nat.mul_le_mul_left 52 r1
  have h2 := Nat.mul_le_mul_left 113 r2
  have h4 := Nat.mul_le_mul_left 76 r4
  have h5 := Nat.mul_le_mul_left 23 r5
  have h6 := Nat.mul_le_mul_left 21 r6
  have h7 := Nat.mul_le_mul_left 72 r7
  have h9 := Nat.mul_le_mul_left 36 r9
  have h10 := Nat.mul_le_mul_left 30 r10
  have h11 := Nat.mul_le_mul_left 53 r11
  have h12 := Nat.mul_le_mul_left 21 r12
  have h14 := Nat.mul_le_mul_left 46 r14
  have h15 := Nat.mul_le_mul_left 30 r15
  have total := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h0 h1) h2) h4) h5) h6) h7) h9) h10) h11) h12) h14) h15)
  clear r0 h0 r1 h1 r2 h2 r4 h4 r5 h5 r6 h6 r7 h7 r9 h9 r10 h10 r11 h11 r12 h12 r14 h14 r15 h15
  lia
#print axioms pairBound
#print axioms symbolBound
#print axioms bound
