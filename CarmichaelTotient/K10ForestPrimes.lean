/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes
-/
module

public import CarmichaelTotient.K10ForestKernel
public import CarmichaelTotient.K10ForestPrimes01
public import CarmichaelTotient.K10ForestPrimes02
public import CarmichaelTotient.K10ForestPrimes03
public import CarmichaelTotient.K10ForestPrimes04
public import CarmichaelTotient.K10ForestPrimes05
public import CarmichaelTotient.K10ForestPrimes06
public import CarmichaelTotient.K10ForestPrimes07
public import CarmichaelTotient.K10ForestPrimes08
public import CarmichaelTotient.K10ForestPrimes09
public import CarmichaelTotient.K10ForestPrimes10
public import CarmichaelTotient.K10ForestPrimes11
public import CarmichaelTotient.K10ForestPrimes12
public import CarmichaelTotient.K10ForestPrimes13
public import CarmichaelTotient.K10ForestPrimes14
public import CarmichaelTotient.K10ForestPrimes15

@[expose] public section

namespace CarmichaelTotient.K10Forest

/-- Every index `< 3154` in `getK10Prime` is a kernel-verified prime. -/
theorem k10Prime_lt_prime : ∀ j < 3154, Nat.Prime (getK10Prime j) := by
  have h0 : ∀ j < 0, Nat.Prime (getK10Prime j) := fun _ hj => absurd hj (Nat.not_lt_zero _)
  have h1 : ∀ j < 55, Nat.Prime (getK10Prime j) := by
    have h := checkPrimeBatch_sound h0 primeCerts01_0_ok
    rwa [primeCerts01_0_len] at h
  have h2 : ∀ j < 110, Nat.Prime (getK10Prime j) := by
    have h := checkPrimeBatch_sound h1 primeCerts01_1_ok
    rwa [primeCerts01_1_len] at h
  have h3 : ∀ j < 165, Nat.Prime (getK10Prime j) := by
    have h := checkPrimeBatch_sound h2 primeCerts01_2_ok
    rwa [primeCerts01_2_len] at h
  have h4 : ∀ j < 220, Nat.Prime (getK10Prime j) := by
    have h := checkPrimeBatch_sound h3 primeCerts01_3_ok
    rwa [primeCerts01_3_len] at h
  have h5 : ∀ j < 275, Nat.Prime (getK10Prime j) := by
    have h := checkPrimeBatch_sound h4 primeCerts02_0_ok
    rwa [primeCerts02_0_len] at h
  have h6 : ∀ j < 330, Nat.Prime (getK10Prime j) := by
    have h := checkPrimeBatch_sound h5 primeCerts02_1_ok
    rwa [primeCerts02_1_len] at h
  have h7 : ∀ j < 385, Nat.Prime (getK10Prime j) := by
    have h := checkPrimeBatch_sound h6 primeCerts02_2_ok
    rwa [primeCerts02_2_len] at h
  have h8 : ∀ j < 440, Nat.Prime (getK10Prime j) := by
    have h := checkPrimeBatch_sound h7 primeCerts02_3_ok
    rwa [primeCerts02_3_len] at h
  have h9 : ∀ j < 495, Nat.Prime (getK10Prime j) := by
    have h := checkPrimeBatch_sound h8 primeCerts03_0_ok
    rwa [primeCerts03_0_len] at h
  have h10 : ∀ j < 550, Nat.Prime (getK10Prime j) := by
    have h := checkPrimeBatch_sound h9 primeCerts03_1_ok
    rwa [primeCerts03_1_len] at h
  have h11 : ∀ j < 605, Nat.Prime (getK10Prime j) := by
    have h := checkPrimeBatch_sound h10 primeCerts03_2_ok
    rwa [primeCerts03_2_len] at h
  have h12 : ∀ j < 660, Nat.Prime (getK10Prime j) := by
    have h := checkPrimeBatch_sound h11 primeCerts03_3_ok
    rwa [primeCerts03_3_len] at h
  have h13 : ∀ j < 715, Nat.Prime (getK10Prime j) := by
    have h := checkPrimeBatch_sound h12 primeCerts04_0_ok
    rwa [primeCerts04_0_len] at h
  have h14 : ∀ j < 770, Nat.Prime (getK10Prime j) := by
    have h := checkPrimeBatch_sound h13 primeCerts04_1_ok
    rwa [primeCerts04_1_len] at h
  have h15 : ∀ j < 825, Nat.Prime (getK10Prime j) := by
    have h := checkPrimeBatch_sound h14 primeCerts04_2_ok
    rwa [primeCerts04_2_len] at h
  have h16 : ∀ j < 880, Nat.Prime (getK10Prime j) := by
    have h := checkPrimeBatch_sound h15 primeCerts04_3_ok
    rwa [primeCerts04_3_len] at h
  have h17 : ∀ j < 935, Nat.Prime (getK10Prime j) := by
    have h := checkPrimeBatch_sound h16 primeCerts05_0_ok
    rwa [primeCerts05_0_len] at h
  have h18 : ∀ j < 990, Nat.Prime (getK10Prime j) := by
    have h := checkPrimeBatch_sound h17 primeCerts05_1_ok
    rwa [primeCerts05_1_len] at h
  have h19 : ∀ j < 1045, Nat.Prime (getK10Prime j) := by
    have h := checkPrimeBatch_sound h18 primeCerts05_2_ok
    rwa [primeCerts05_2_len] at h
  have h20 : ∀ j < 1100, Nat.Prime (getK10Prime j) := by
    have h := checkPrimeBatch_sound h19 primeCerts05_3_ok
    rwa [primeCerts05_3_len] at h
  have h21 : ∀ j < 1155, Nat.Prime (getK10Prime j) := by
    have h := checkPrimeBatch_sound h20 primeCerts06_0_ok
    rwa [primeCerts06_0_len] at h
  have h22 : ∀ j < 1210, Nat.Prime (getK10Prime j) := by
    have h := checkPrimeBatch_sound h21 primeCerts06_1_ok
    rwa [primeCerts06_1_len] at h
  have h23 : ∀ j < 1265, Nat.Prime (getK10Prime j) := by
    have h := checkPrimeBatch_sound h22 primeCerts06_2_ok
    rwa [primeCerts06_2_len] at h
  have h24 : ∀ j < 1320, Nat.Prime (getK10Prime j) := by
    have h := checkPrimeBatch_sound h23 primeCerts06_3_ok
    rwa [primeCerts06_3_len] at h
  have h25 : ∀ j < 1375, Nat.Prime (getK10Prime j) := by
    have h := checkPrimeBatch_sound h24 primeCerts07_0_ok
    rwa [primeCerts07_0_len] at h
  have h26 : ∀ j < 1430, Nat.Prime (getK10Prime j) := by
    have h := checkPrimeBatch_sound h25 primeCerts07_1_ok
    rwa [primeCerts07_1_len] at h
  have h27 : ∀ j < 1485, Nat.Prime (getK10Prime j) := by
    have h := checkPrimeBatch_sound h26 primeCerts07_2_ok
    rwa [primeCerts07_2_len] at h
  have h28 : ∀ j < 1540, Nat.Prime (getK10Prime j) := by
    have h := checkPrimeBatch_sound h27 primeCerts07_3_ok
    rwa [primeCerts07_3_len] at h
  have h29 : ∀ j < 1595, Nat.Prime (getK10Prime j) := by
    have h := checkPrimeBatch_sound h28 primeCerts08_0_ok
    rwa [primeCerts08_0_len] at h
  have h30 : ∀ j < 1650, Nat.Prime (getK10Prime j) := by
    have h := checkPrimeBatch_sound h29 primeCerts08_1_ok
    rwa [primeCerts08_1_len] at h
  have h31 : ∀ j < 1705, Nat.Prime (getK10Prime j) := by
    have h := checkPrimeBatch_sound h30 primeCerts08_2_ok
    rwa [primeCerts08_2_len] at h
  have h32 : ∀ j < 1760, Nat.Prime (getK10Prime j) := by
    have h := checkPrimeBatch_sound h31 primeCerts08_3_ok
    rwa [primeCerts08_3_len] at h
  have h33 : ∀ j < 1815, Nat.Prime (getK10Prime j) := by
    have h := checkPrimeBatch_sound h32 primeCerts09_0_ok
    rwa [primeCerts09_0_len] at h
  have h34 : ∀ j < 1870, Nat.Prime (getK10Prime j) := by
    have h := checkPrimeBatch_sound h33 primeCerts09_1_ok
    rwa [primeCerts09_1_len] at h
  have h35 : ∀ j < 1925, Nat.Prime (getK10Prime j) := by
    have h := checkPrimeBatch_sound h34 primeCerts09_2_ok
    rwa [primeCerts09_2_len] at h
  have h36 : ∀ j < 1980, Nat.Prime (getK10Prime j) := by
    have h := checkPrimeBatch_sound h35 primeCerts09_3_ok
    rwa [primeCerts09_3_len] at h
  have h37 : ∀ j < 2035, Nat.Prime (getK10Prime j) := by
    have h := checkPrimeBatch_sound h36 primeCerts10_0_ok
    rwa [primeCerts10_0_len] at h
  have h38 : ∀ j < 2090, Nat.Prime (getK10Prime j) := by
    have h := checkPrimeBatch_sound h37 primeCerts10_1_ok
    rwa [primeCerts10_1_len] at h
  have h39 : ∀ j < 2145, Nat.Prime (getK10Prime j) := by
    have h := checkPrimeBatch_sound h38 primeCerts10_2_ok
    rwa [primeCerts10_2_len] at h
  have h40 : ∀ j < 2200, Nat.Prime (getK10Prime j) := by
    have h := checkPrimeBatch_sound h39 primeCerts10_3_ok
    rwa [primeCerts10_3_len] at h
  have h41 : ∀ j < 2255, Nat.Prime (getK10Prime j) := by
    have h := checkPrimeBatch_sound h40 primeCerts11_0_ok
    rwa [primeCerts11_0_len] at h
  have h42 : ∀ j < 2310, Nat.Prime (getK10Prime j) := by
    have h := checkPrimeBatch_sound h41 primeCerts11_1_ok
    rwa [primeCerts11_1_len] at h
  have h43 : ∀ j < 2365, Nat.Prime (getK10Prime j) := by
    have h := checkPrimeBatch_sound h42 primeCerts11_2_ok
    rwa [primeCerts11_2_len] at h
  have h44 : ∀ j < 2420, Nat.Prime (getK10Prime j) := by
    have h := checkPrimeBatch_sound h43 primeCerts11_3_ok
    rwa [primeCerts11_3_len] at h
  have h45 : ∀ j < 2475, Nat.Prime (getK10Prime j) := by
    have h := checkPrimeBatch_sound h44 primeCerts12_0_ok
    rwa [primeCerts12_0_len] at h
  have h46 : ∀ j < 2530, Nat.Prime (getK10Prime j) := by
    have h := checkPrimeBatch_sound h45 primeCerts12_1_ok
    rwa [primeCerts12_1_len] at h
  have h47 : ∀ j < 2585, Nat.Prime (getK10Prime j) := by
    have h := checkPrimeBatch_sound h46 primeCerts12_2_ok
    rwa [primeCerts12_2_len] at h
  have h48 : ∀ j < 2640, Nat.Prime (getK10Prime j) := by
    have h := checkPrimeBatch_sound h47 primeCerts12_3_ok
    rwa [primeCerts12_3_len] at h
  have h49 : ∀ j < 2695, Nat.Prime (getK10Prime j) := by
    have h := checkPrimeBatch_sound h48 primeCerts13_0_ok
    rwa [primeCerts13_0_len] at h
  have h50 : ∀ j < 2750, Nat.Prime (getK10Prime j) := by
    have h := checkPrimeBatch_sound h49 primeCerts13_1_ok
    rwa [primeCerts13_1_len] at h
  have h51 : ∀ j < 2805, Nat.Prime (getK10Prime j) := by
    have h := checkPrimeBatch_sound h50 primeCerts13_2_ok
    rwa [primeCerts13_2_len] at h
  have h52 : ∀ j < 2860, Nat.Prime (getK10Prime j) := by
    have h := checkPrimeBatch_sound h51 primeCerts13_3_ok
    rwa [primeCerts13_3_len] at h
  have h53 : ∀ j < 2915, Nat.Prime (getK10Prime j) := by
    have h := checkPrimeBatch_sound h52 primeCerts14_0_ok
    rwa [primeCerts14_0_len] at h
  have h54 : ∀ j < 2970, Nat.Prime (getK10Prime j) := by
    have h := checkPrimeBatch_sound h53 primeCerts14_1_ok
    rwa [primeCerts14_1_len] at h
  have h55 : ∀ j < 3025, Nat.Prime (getK10Prime j) := by
    have h := checkPrimeBatch_sound h54 primeCerts14_2_ok
    rwa [primeCerts14_2_len] at h
  have h56 : ∀ j < 3080, Nat.Prime (getK10Prime j) := by
    have h := checkPrimeBatch_sound h55 primeCerts14_3_ok
    rwa [primeCerts14_3_len] at h
  have h57 : ∀ j < 3135, Nat.Prime (getK10Prime j) := by
    have h := checkPrimeBatch_sound h56 primeCerts15_0_ok
    rwa [primeCerts15_0_len] at h
  have h58 : ∀ j < 3154, Nat.Prime (getK10Prime j) := by
    have h := checkPrimeBatch_sound h57 primeCerts15_1_ok
    rwa [primeCerts15_1_len] at h
  exact h58

/-- Total primality theorem for `getK10Prime` across all `idx : ℕ`. -/
theorem getK10Prime_prime (idx : ℕ) : Nat.Prime (getK10Prime idx) := by
  by_cases hlt : idx < 3154
  · exact k10Prime_lt_prime idx hlt
  · unfold getK10Prime
    have hf : Nat.blt idx 3154 = false := by
      cases h : Nat.blt idx 3154
      · rfl
      · exact absurd (Eq.mp Nat.blt_eq h) hlt
    rw [hf]
    exact Nat.prime_two

end CarmichaelTotient.K10Forest
