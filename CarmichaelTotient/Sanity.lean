/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Challenge

/-!
# Literal-Mode Statement-Fidelity Sanity Checks for `CarmichaelChallenge`

Provides:
1. Positive and negative tests covering all 34 kernel-audited definitions in `Challenge.lean`
   (the 26 specification definitions/structures/inductives and the 8 registered open problems).
2. Unconditional hypothesis-satisfiability witnesses (`_nonvacuous`) for all 44 ordinary
   substantive-premise compared theorems in `Challenge.lean` (the 10 zero-binder and
   4 carrier-only `ℕ` theorems have `witness_coverage = inapplicable`).
3. Pure-kernel conditional hypothesis-satisfiability receipts (`_cond : L ↔ ¬ D`) for all
   60 compared theorems whose hypothesis satisfiability is equivalent to the falsity of a
   registered open problem.
-/

@[expose] public section

namespace CarmichaelSanity

open CarmichaelChallenge

/-! ## Elementary Self-Contained Helpers (used by witnesses & conditional receipts) -/

private lemma four_dvd_of_cc {x : ℕ} (hx : IsCarmichaelCounterexample x) : 4 ∣ x := by
  rcases hx with ⟨hxpos, huniq⟩
  have h2 : 2 ∣ x := by
    by_contra hodd
    have hcop : Nat.Coprime 2 x := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 hodd
    have hphi : Nat.totient (2 * x) = Nat.totient x := by
      rw [Nat.totient_mul hcop, Nat.totient_two, one_mul]
    have heq := huniq (2 * x) hphi
    omega
  rcases h2 with ⟨y, rfl⟩
  have hypos : 0 < y := by omega
  have h2y : 2 ∣ y := by
    by_contra hodd
    have hcop : Nat.Coprime 2 y := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 hodd
    have hphi : Nat.totient y = Nat.totient (2 * y) := by
      rw [Nat.totient_mul hcop, Nat.totient_two, one_mul]
    have heq := huniq y hphi
    omega
  rcases h2y with ⟨z, rfl⟩
  exact ⟨z, by ring⟩

private lemma nine_dvd_of_cc {x : ℕ} (hx : IsCarmichaelCounterexample x) : 9 ∣ x := by
  have h4 := four_dvd_of_cc hx
  rcases hx with ⟨hxpos, huniq⟩
  have h3 : 3 ∣ x := by
    by_contra h3
    rcases h4 with ⟨q, rfl⟩
    have h2dvd : 2 ∣ 2 * q := ⟨q, rfl⟩
    have hphi2 : Nat.totient (4 * q) = 2 * Nat.totient (2 * q) := by
      have : 4 * q = 2 * (2 * q) := by ring
      rw [this, Nat.totient_mul_of_prime_of_dvd Nat.prime_two h2dvd]
    have h3not : ¬ 3 ∣ 2 * q := fun h => h3 (dvd_trans h ⟨2, by ring⟩)
    have hcop : Nat.Coprime 3 (2 * q) := (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 h3not
    have hphi3 : Nat.totient (3 * (2 * q)) = Nat.totient (4 * q) := by
      rw [Nat.totient_mul hcop, Nat.totient_prime Nat.prime_three, hphi2]
    have heq := huniq (3 * (2 * q)) hphi3
    omega
  rcases h3 with ⟨z, rfl⟩
  have h3z : 3 ∣ z := by
    by_contra h3z
    have hcop : Nat.Coprime 3 z := (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 h3z
    have h2z : 2 ∣ z := by
      have hcop23 : Nat.Coprime 2 3 := by decide
      exact hcop23.dvd_of_dvd_mul_left (dvd_trans ⟨2, by norm_num⟩ h4)
    have hphi : Nat.totient (2 * z) = Nat.totient (3 * z) := by
      rw [Nat.totient_mul_of_prime_of_dvd Nat.prime_two h2z,
        Nat.totient_mul hcop, Nat.totient_prime Nat.prime_three]
    have heq := huniq (2 * z) hphi
    omega
  rcases h3z with ⟨w, rfl⟩
  exact ⟨w, by ring⟩

private lemma fortynine_dvd_of_cc {x : ℕ} (hx : IsCarmichaelCounterexample x) : 49 ∣ x := by
  have totient_six_mul_of_dvd : ∀ {w : ℕ}, 2 ∣ w → 3 ∣ w → Nat.totient (6 * w) = 6 * Nat.totient w := by
    intro w h2 h3
    have h2_3w : 2 ∣ 3 * w := dvd_mul_of_dvd_right h2 3
    have h6 : 6 * w = 2 * (3 * w) := by ring
    rw [h6, Nat.totient_mul_of_prime_of_dvd Nat.prime_two h2_3w,
      Nat.totient_mul_of_prime_of_dvd Nat.prime_three h3]
    ring
  have h4 := four_dvd_of_cc hx
  have h9 := nine_dvd_of_cc hx
  have h36 : 36 ∣ x := (show Nat.Coprime 4 9 by decide).mul_dvd_of_dvd_of_dvd h4 h9
  rcases hx with ⟨hxpos, huniq⟩
  have h7 : 7 ∣ x := by
    by_contra h7
    rcases h36 with ⟨q, rfl⟩
    have h2 : 2 ∣ 6 * q := ⟨3 * q, by ring⟩
    have h3 : 3 ∣ 6 * q := ⟨2 * q, by ring⟩
    have h7not : ¬ 7 ∣ 6 * q := fun h => h7 (dvd_trans h ⟨6, by ring⟩)
    have hcop : Nat.Coprime 7 (6 * q) := (Nat.Prime.coprime_iff_not_dvd (by decide)).2 h7not
    have hphi : Nat.totient (7 * (6 * q)) = Nat.totient (36 * q) := by
      have h36eq : 36 * q = 6 * (6 * q) := by ring
      rw [h36eq, totient_six_mul_of_dvd h2 h3, Nat.totient_mul hcop,
        Nat.totient_prime (by decide)]
    have heq := huniq (7 * (6 * q)) hphi
    omega
  rcases h7 with ⟨u, rfl⟩
  have h7u : 7 ∣ u := by
    by_contra h7u
    have hcop : Nat.Coprime 7 u := (Nat.Prime.coprime_iff_not_dvd (by decide)).2 h7u
    have h2u : 2 ∣ u := (show Nat.Coprime 2 7 by decide).dvd_of_dvd_mul_left (dvd_trans ⟨2, rfl⟩ h4)
    have h3u : 3 ∣ u := (show Nat.Coprime 3 7 by decide).dvd_of_dvd_mul_left (dvd_trans ⟨3, rfl⟩ h9)
    have hphi : Nat.totient (6 * u) = Nat.totient (7 * u) := by
      rw [totient_six_mul_of_dvd h2u h3u, Nat.totient_mul hcop,
        show Nat.totient 7 = 6 by decide]
    have heq := huniq (6 * u) hphi
    omega
  rcases h7u with ⟨v, rfl⟩
  exact ⟨v, by ring⟩

def sampleCase1Cert : Case1Certificate where
  ι := PEmpty
  decEq := inferInstance
  chunks := ∅
  chunkPrimes := fun e => e.elim
  pairwiseDisjoint := by simp
  allForced := by simp
  b0 := 5
  hb0 := by decide
  bc := fun e => e.elim
  hbc := by simp
  p10 := 1
  q10 := 4
  hq10 := by decide
  hlog := by decide

def sampleCase2Cert : Case2Certificate where
  ι := PEmpty
  decEq := inferInstance
  chunks := ∅
  chunkPrimes := fun e => e.elim
  pairwiseDisjoint := by simp
  allForced := by simp
  b0 := 6
  hb0 := by decide
  bc := fun e => e.elim
  hbc := by simp
  p10 := 1
  q10 := 4
  hq10 := by decide
  hlog := by decide

def sampleBoundCert : CarmichaelBoundCertificate where
  case1 := sampleCase1Cert
  case2 := sampleCase2Cert

def sampleCase1CertChunk : Case1Certificate where
  ι := Unit
  decEq := inferInstance
  chunks := {()}
  chunkPrimes := fun _ => {7}
  pairwiseDisjoint := fun a _ b _ hab => absurd (Subsingleton.elim a b) hab
  allForced := fun _ _ p hp => by
    simp only [Finset.mem_singleton] at hp
    subst hp
    exact ForcedCase1.step6 (K := ∅) (by simp) (by decide)
  b0 := 5
  hb0 := by decide
  bc := fun _ => 5
  hbc := fun _ _ => by simp
  p10 := 1
  q10 := 4
  hq10 := by decide
  hlog := by decide

def sampleCase2CertChunk : Case2Certificate where
  ι := Unit
  decEq := inferInstance
  chunks := {()}
  chunkPrimes := fun _ => {7}
  pairwiseDisjoint := fun a _ b _ hab => absurd (Subsingleton.elim a b) hab
  allForced := fun _ _ p hp => by
    simp only [Finset.mem_singleton] at hp
    subst hp
    exact ForcedCase2.step6 (K := ∅) (by simp) (by decide)
  b0 := 6
  hb0 := by decide
  bc := fun _ => 5
  hbc := fun _ _ => by simp
  p10 := 1
  q10 := 4
  hq10 := by decide
  hlog := by decide

def sampleBoundCertLeftMin : CarmichaelBoundCertificate where
  case1 := sampleCase1Cert
  case2 := sampleCase2CertChunk

def sampleBoundCertRightMin : CarmichaelBoundCertificate where
  case1 := sampleCase1CertChunk
  case2 := sampleCase2Cert

def sampleBoundCertChunkBoth : CarmichaelBoundCertificate where
  case1 := sampleCase1CertChunk
  case2 := sampleCase2CertChunk

private lemma forcedCase1_ge_seven {n : ℕ} (h : ForcedCase1 n) : 7 ≤ n := by
  induction h with
  | @step6 K _ _ ih =>
    have hQ : 1 ≤ ∏ q ∈ K, q := Finset.one_le_prod fun q hq => by
      have := ih q hq; omega
    omega
  | @step12 K _ _ ih =>
    have hQ : 1 ≤ ∏ q ∈ K, q := Finset.one_le_prod fun q hq => by
      have := ih q hq; omega
    omega

private lemma forcedCase2_ge_seven {n : ℕ} (h : ForcedCase2 n) : 7 ≤ n := by
  induction h with
  | @step6 K _ _ ih =>
    have hQ : 1 ≤ ∏ q ∈ K, q := Finset.one_le_prod fun q hq => by
      have := ih q hq; omega
    omega
  | @step18 K _ _ ih =>
    have hQ : 1 ≤ ∏ q ∈ K, q := Finset.one_le_prod fun q hq => by
      have := ih q hq; omega
    omega

private lemma sampleBoundCert_digits :
    CarmichaelBoundCertificate.digits sampleBoundCert = 1 := by
  decide

private lemma k10RungCert0 : K10RungCertificate 0 := by
  refine ⟨fun a b hr => ?_⟩
  rcases hr with ⟨ha, hb, hlt⟩
  have h1 : 1 ≤ 2 ^ (a + 1) := Nat.one_le_pow _ _ (by decide)
  have h2 : 1 ≤ 5 ^ (b - 1) := Nat.one_le_pow _ _ (by decide)
  have : 1 ≤ 2 ^ (a + 1) * 5 ^ (b - 1) := by nlinarith
  simp at hlt

private lemma exists_minimal_of_exists_cc (h : ∃ x : ℕ, IsCarmichaelCounterexample x) :
    ∃ x : ℕ, IsMinimalCounterexample x := by
  classical
  refine ⟨Nat.find h, Nat.find_spec h, fun y hy => Nat.find_min h hy⟩

private lemma reduced_of_minimal {x : ℕ} (hx : IsMinimalCounterexample x) :
    IsReducedCounterexample x :=
  ⟨hx.1, fun d _ hlt => hx.2 d hlt⟩

private lemma not_totient_odd_gt_one {m k : ℕ} (hodd : Odd k) (hk : 1 < k)
    (hphi : Nat.totient m = k) : False := by
  by_cases hm : 3 ≤ m
  · have hev : Even (Nat.totient m) := Nat.totient_even (by omega)
    rw [hphi] at hev
    rcases hev with ⟨a, ha⟩
    rcases hodd with ⟨b, hb⟩
    omega
  · have hcases : m = 0 ∨ m = 1 ∨ m = 2 := by omega
    rcases hcases with rfl | rfl | rfl <;> (simp at hphi; omega)

/-! ## Section 1: Positive & Negative Sanity Tests for All 34 Spec Definitions -/

theorem IsCarmichaelCounterexample_pos (x : ℕ) (hx : 0 < x)
    (huniq : ∀ y : ℕ, Nat.totient y = Nat.totient x → y = x) :
    IsCarmichaelCounterexample x := ⟨hx, huniq⟩

theorem IsCarmichaelCounterexample_neg : ¬ IsCarmichaelCounterexample 1 := by
  rintro ⟨_, huniq⟩
  have h := huniq 2 (by decide)
  omega

theorem IsCarmichaelCounterexample_zero_neg : ¬ IsCarmichaelCounterexample 0 := by
  rintro ⟨hpos, _⟩
  omega

theorem IsReducedCounterexample_pos (x : ℕ) (hx : IsCarmichaelCounterexample x)
    (hred : ∀ d : ℕ, d ∣ x → d < x → ¬ IsCarmichaelCounterexample d) :
    IsReducedCounterexample x := ⟨hx, hred⟩

theorem IsReducedCounterexample_neg : ¬ IsReducedCounterexample 1 :=
  fun h => IsCarmichaelCounterexample_neg h.1

theorem IsReducedCounterexample_proper_divisor_neg {d x : ℕ}
    (hd : IsCarmichaelCounterexample d) (hdvd : d ∣ x) (hlt : d < x) :
    ¬ IsReducedCounterexample x :=
  fun hx => hx.2 d hdvd hlt hd

theorem IsMinimalCounterexample_pos (x : ℕ) (hx : IsCarmichaelCounterexample x)
    (hmin : ∀ y : ℕ, y < x → ¬ IsCarmichaelCounterexample y) :
    IsMinimalCounterexample x := ⟨hx, hmin⟩

theorem IsMinimalCounterexample_neg : ¬ IsMinimalCounterexample 1 :=
  fun h => IsCarmichaelCounterexample_neg h.1

theorem IsMinimalCounterexample_smaller_neg {y x : ℕ}
    (hy : IsCarmichaelCounterexample y) (hlt : y < x) :
    ¬ IsMinimalCounterexample x :=
  fun hx => hx.2 y hlt hy

theorem rad_pos_test : rad 1 = 1 := by
  simp [rad]

theorem rad_neg_test : rad 2 ≠ 1 := by
  have h2 : (2 : ℕ).primeFactors = {2} := Nat.Prime.primeFactors Nat.prime_two
  simp [rad, h2]

theorem rad_zero_test : rad 0 = 1 := by
  simp [rad]

theorem rad_twelve_test : rad 12 = 6 := by
  have h6 : (6 : ℕ) = 2 * 3 := by norm_num
  have hpf6 : (6 : ℕ).primeFactors = {2, 3} := by
    rw [h6, Nat.primeFactors_mul (by norm_num) (by norm_num),
      Nat.Prime.primeFactors Nat.prime_two, Nat.Prime.primeFactors Nat.prime_three]
    rfl
  have h12 : (12 : ℕ) = 2 * 6 := by norm_num
  have hpf12 : (12 : ℕ).primeFactors = {2, 3} := by
    rw [h12, Nat.primeFactors_mul (by norm_num) (by norm_num),
      Nat.Prime.primeFactors Nat.prime_two, hpf6]
    ext p
    simp
  simp [rad, hpf12]

theorem IsDivisibleTotientWitness_pos : IsDivisibleTotientWitness 1 1 :=
  ⟨⟨1, by decide, rfl⟩, fun _ _ _ => one_dvd _⟩

theorem IsDivisibleTotientWitness_nine_fiftyfour : IsDivisibleTotientWitness 9 54 := by
  have h81_tot : Nat.totient 81 = 54 := by
    have h81 : (81 : ℕ) = 3 ^ 4 := by norm_num
    rw [h81, Nat.totient_prime_pow Nat.prime_three (by norm_num)]
    norm_num
  refine ⟨⟨81, by norm_num, h81_tot⟩, ?_⟩
  intro y hy_pos hy_tot
  have hy_ne : y ≠ 0 := Nat.ne_of_gt hy_pos
  have hno_ge5 : ∀ q ∈ y.primeFactors, q = 2 ∨ q = 3 := by
    intro q hq_mem
    have hqp : Nat.Prime q := Nat.prime_of_mem_primeFactors hq_mem
    have hq_dvd : q ∣ y := Nat.dvd_of_mem_primeFactors hq_mem
    have hqm1_dvd : q - 1 ∣ 54 := by
      rw [← hy_tot, ← Nat.totient_prime hqp]
      exact Nat.totient_dvd_of_dvd hq_dvd
    have hq2 := hqp.two_le
    have hdiv54 :
        q - 1 = 1 ∨ q - 1 = 2 ∨ q - 1 = 3 ∨ q - 1 = 6 ∨
          q - 1 = 9 ∨ q - 1 = 18 ∨ q - 1 = 27 ∨ q - 1 = 54 := by
      rcases hqm1_dvd with ⟨c, hc⟩
      have hc_pos : 0 < c := by nlinarith
      by_cases hd : q - 1 ≤ 7
      · have hle : q - 1 = 1 ∨ q - 1 = 2 ∨ q - 1 = 3 ∨ q - 1 = 4 ∨
            q - 1 = 5 ∨ q - 1 = 6 ∨ q - 1 = 7 := by omega
        rcases hle with h | h | h | h | h | h | h <;> rw [h] at hc <;> omega
      · have hc_ub : c ≤ 6 := by nlinarith
        have hc_le : c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6 := by omega
        rcases hc_le with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    have hcases : q = 2 ∨ q = 3 ∨ q = 7 ∨ q = 19 := by
      rcases hdiv54 with h | h | h | h | h | h | h | h
      · exact Or.inl (by omega)
      · exact Or.inr (Or.inl (by omega))
      · exfalso
        have hq4 : q = 4 := by omega
        subst hq4
        exact absurd hqp (by decide)
      · exact Or.inr (Or.inr (Or.inl (by omega)))
      · exfalso
        have hq10 : q = 10 := by omega
        subst hq10
        exact absurd hqp (by decide)
      · exact Or.inr (Or.inr (Or.inr (by omega)))
      · exfalso
        have hq28 : q = 28 := by omega
        subst hq28
        exact absurd hqp (by decide)
      · exfalso
        have hq55 : q = 55 := by omega
        subst hq55
        exact absurd hqp (by decide)
    rcases hcases with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exfalso
      have h7_sq : ¬ 7 ^ 2 ∣ y := by
        intro hsq
        have hd := Nat.totient_dvd_of_dvd hsq
        rw [Nat.totient_prime_pow hqp (by norm_num), hy_tot] at hd
        norm_num at hd
      have hcop7 : Nat.Coprime 7 (y / 7) := by
        rw [hqp.coprime_iff_not_dvd]
        rintro ⟨t, ht⟩
        apply h7_sq
        have hmul : 7 * (y / 7) = y := Nat.mul_div_cancel' hq_dvd
        exact ⟨t, by rw [← hmul, ht]; ring⟩
      have hmul_tot : Nat.totient 7 * Nat.totient (y / 7) = 54 := by
        rw [← Nat.totient_mul hcop7, Nat.mul_div_cancel' hq_dvd, hy_tot]
      have h6 : Nat.totient 7 = 6 := by rw [Nat.totient_prime hqp]
      rw [h6] at hmul_tot
      have htot9 : Nat.totient (y / 7) = 9 := by omega
      exact not_totient_odd_gt_one ⟨4, by norm_num⟩ (by norm_num) htot9
    · exfalso
      have h19_sq : ¬ 19 ^ 2 ∣ y := by
        intro hsq
        have hd := Nat.totient_dvd_of_dvd hsq
        rw [Nat.totient_prime_pow hqp (by norm_num), hy_tot] at hd
        norm_num at hd
      have hcop19 : Nat.Coprime 19 (y / 19) := by
        rw [hqp.coprime_iff_not_dvd]
        rintro ⟨t, ht⟩
        apply h19_sq
        have hmul : 19 * (y / 19) = y := Nat.mul_div_cancel' hq_dvd
        exact ⟨t, by rw [← hmul, ht]; ring⟩
      have hmul_tot : Nat.totient 19 * Nat.totient (y / 19) = 54 := by
        rw [← Nat.totient_mul hcop19, Nat.mul_div_cancel' hq_dvd, hy_tot]
      have h18 : Nat.totient 19 = 18 := by rw [Nat.totient_prime hqp]
      rw [h18] at hmul_tot
      have htot3 : Nat.totient (y / 19) = 3 := by omega
      exact not_totient_odd_gt_one ⟨1, by norm_num⟩ (by norm_num) htot3
  have hsub : y.primeFactors ⊆ {2, 3} := by
    intro q hq
    rcases hno_ge5 q hq with rfl | rfl <;> simp
  set a := y.factorization 2
  set b := y.factorization 3
  have hy_eq : y = 2 ^ a * 3 ^ b := by
    have hprod := Nat.prod_factorization_pow_eq_self hy_ne
    rw [Finsupp.prod] at hprod
    rw [← hprod]
    have hsup : y.factorization.support ⊆ {2, 3} := by
      simpa [Nat.support_factorization] using hsub
    rw [Finset.prod_subset hsup]
    · simp [a, b, Finset.prod_pair (by decide : (2 : ℕ) ≠ 3)]
    · intro q _ hq
      simp [Finsupp.notMem_support_iff.mp hq]
  have hcop : Nat.Coprime (2 ^ a) (3 ^ b) :=
    (by decide : Nat.Coprime 2 3).pow a b
  have htot_mul : Nat.totient (2 ^ a) * Nat.totient (3 ^ b) = 54 := by
    rw [← Nat.totient_mul hcop, ← hy_eq, hy_tot]
  have h3_not_dvd_pow2 : ∀ k : ℕ, ¬ 3 ∣ 2 ^ k := fun k h => by
    have : 3 ∣ 2 := Nat.prime_three.dvd_of_dvd_pow h
    omega
  have h3_not_dvd_tot2 : ¬ 3 ∣ Nat.totient (2 ^ a) := by
    cases a with
    | zero => norm_num
    | succ a' =>
      rw [Nat.totient_prime_pow Nat.prime_two (Nat.succ_pos a')]
      simpa using h3_not_dvd_pow2 a'
  have hb2 : 2 ≤ b := by
    by_contra hlt
    have hb_cases : b = 0 ∨ b = 1 := by omega
    rcases hb_cases with hb0 | hb1
    · rw [hb0] at htot_mul
      simp only [pow_zero, Nat.totient_one, mul_one] at htot_mul
      exact h3_not_dvd_tot2 (by rw [htot_mul]; norm_num)
    · rw [hb1] at htot_mul
      have hphi3 : Nat.totient (3 ^ 1) = 2 := by
        rw [pow_one, Nat.totient_prime Nat.prime_three]
      rw [hphi3] at htot_mul
      have htot2 : Nat.totient (2 ^ a) = 27 := by omega
      exact h3_not_dvd_tot2 (by rw [htot2]; norm_num)
  rw [hy_eq]
  exact dvd_mul_of_dvd_right (by
    change 3 ^ 2 ∣ 3 ^ b
    exact Nat.pow_dvd_pow 3 hb2) (2 ^ a)

theorem IsDivisibleTotientWitness_neg : ¬ IsDivisibleTotientWitness 2 1 := by
  rintro ⟨_, hall⟩
  have h := hall 1 (by decide) rfl
  omega

theorem IsTotientValue_pos : IsTotientValue 1 := ⟨1, by decide, rfl⟩

theorem IsTotientValue_zero_neg : ¬ IsTotientValue 0 := by
  rintro ⟨y, hy, hphi⟩
  have hpos : 0 < Nat.totient y := Nat.totient_pos.2 hy
  omega

theorem IsTotientValue_neg : ¬ IsTotientValue 3 := by
  rintro ⟨y, _, hy⟩
  by_cases h : 3 ≤ y
  · have hev : Even (Nat.totient y) := Nat.totient_even (by omega)
    rw [hy] at hev
    rcases hev with ⟨k, hk⟩
    omega
  · have hy2 : y = 0 ∨ y = 1 ∨ y = 2 := by omega
    rcases hy2 with rfl | rfl | rfl <;> simp_all

theorem IsDivisibleTotientWitness_empty_fiber_neg : ¬ IsDivisibleTotientWitness 2 3 := by
  rintro ⟨hval, _⟩
  exact IsTotientValue_neg hval

theorem V_pos_test : V 0 = 0 := by
  unfold V
  simp

theorem V_neg_test : V 1 ≠ 0 := by
  unfold V
  classical
  have h1 : 1 ∈ (Finset.Icc 1 1).filter (fun n => IsTotientValue n) := by
    simp [IsTotientValue_pos]
  exact Finset.card_ne_zero.2 ⟨1, h1⟩

theorem V_three_test : V 3 = 2 := by
  unfold V
  classical
  have h2 : IsTotientValue 2 := ⟨3, by decide, by decide⟩
  have hfilt : (Finset.Icc 1 3).filter (fun n => IsTotientValue n) = {1, 2} := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨h1, h3⟩, hval⟩
      have hcases : n = 1 ∨ n = 2 ∨ n = 3 := by omega
      rcases hcases with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact absurd hval IsTotientValue_neg
    · rintro (rfl | rfl)
      · exact ⟨⟨by decide, by decide⟩, IsTotientValue_pos⟩
      · exact ⟨⟨by decide, by decide⟩, h2⟩
  rw [hfilt]
  decide

theorem V1_pos_test : V1 0 = 0 := by
  unfold V1
  simp

theorem V1_neg_test : V1 0 ≠ 1 := by
  rw [V1_pos_test]
  decide

theorem V1_one_test : V1 1 = 0 := by
  unfold V1
  classical
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro n hn
  simp only [Finset.mem_Icc] at hn
  have hn1 : n = 1 := by omega
  subst hn1
  rintro ⟨x, hx, hphi⟩
  have h1 := hx.2 1 (by simpa [hphi])
  have h2 := hx.2 2 (by simpa [hphi])
  omega

theorem V1_singleton_step {x : ℕ} (hx : IsCarmichaelCounterexample x) :
    V1 (Nat.totient x) = V1 (Nat.totient x - 1) + 1 := by
  unfold V1
  classical
  set m := Nat.totient x with hm_def
  have hm_pos : 1 ≤ m := Nat.succ_le_of_lt (Nat.totient_pos.2 hx.1)
  have hnotmem : m ∉ (Finset.Icc 1 (m - 1)).filter
      (fun n => ∃ z : ℕ, IsCarmichaelCounterexample z ∧ Nat.totient z = n) := by
    simp only [Finset.mem_filter, Finset.mem_Icc]
    omega
  have hfilt :
      (Finset.Icc 1 m).filter
          (fun n => ∃ z : ℕ, IsCarmichaelCounterexample z ∧ Nat.totient z = n) =
        insert m ((Finset.Icc 1 (m - 1)).filter
          (fun n => ∃ z : ℕ, IsCarmichaelCounterexample z ∧ Nat.totient z = n)) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert]
    constructor
    · rintro ⟨⟨h1, h2⟩, hp⟩
      by_cases hnm : n = m
      · exact Or.inl hnm
      · exact Or.inr ⟨⟨h1, by omega⟩, hp⟩
    · rintro (rfl | ⟨⟨h1, h2⟩, hp⟩)
      · exact ⟨⟨hm_pos, le_rfl⟩, ⟨x, hx, hm_def.symm⟩⟩
      · exact ⟨⟨h1, by omega⟩, hp⟩
  rw [hfilt, Finset.card_insert_of_notMem hnotmem]

theorem VDiv_pos_test : VDiv 0 2 = 0 := by
  unfold VDiv
  simp

theorem VDiv_neg_test : VDiv 0 2 ≠ 1 := by
  rw [VDiv_pos_test]
  decide

theorem VDiv_one_one_test : VDiv 1 1 = 1 := by
  unfold VDiv
  classical
  have hfilt : (Finset.Icc 1 1).filter
      (fun n => IsTotientValue n ∧ ∀ y : ℕ, 0 < y → Nat.totient y = n → 1 ^ 2 ∣ y) = {1} := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨h1, h2⟩, _⟩
      omega
    · rintro rfl
      exact ⟨⟨le_rfl, le_rfl⟩, IsTotientValue_pos, fun _ _ _ => one_dvd _⟩
  rw [hfilt]
  decide

theorem VDiv_one_two_test : VDiv 1 2 = 0 := by
  unfold VDiv
  classical
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro n hn
  simp only [Finset.mem_Icc] at hn
  have hn1 : n = 1 := by omega
  subst hn1
  rintro ⟨_, hall⟩
  have h := hall 1 (by decide) (by decide)
  norm_num at h

theorem VDiv_two_two_test : VDiv 2 2 = 0 := by
  unfold VDiv
  classical
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro n hn
  simp only [Finset.mem_Icc] at hn
  have hcases : n = 1 ∨ n = 2 := by omega
  rcases hcases with rfl | rfl
  · rintro ⟨_, hall⟩
    have h := hall 1 (by decide) (by decide)
    norm_num at h
  · rintro ⟨_, hall⟩
    have h := hall 3 (by decide) (by decide)
    norm_num at h

theorem VDiv_two_two_exists_preimage :
    VDiv 2 2 = 0 ∧ 0 < 4 ∧ Nat.totient 4 = 2 ∧ 2 ^ 2 ∣ 4 :=
  ⟨VDiv_two_two_test, by decide⟩

theorem VDiv_ten_eleven_eq_nine : VDiv 10 11 = VDiv 9 11 := by
  unfold VDiv
  classical
  have h10_not :
      ¬ (IsTotientValue 10 ∧ ∀ y : ℕ, 0 < y → Nat.totient y = 10 → 11 ^ 2 ∣ y) := by
    rintro ⟨_, hall⟩
    have h := hall 11 (by decide) (by decide)
    norm_num at h
  have hfilt :
      (Finset.Icc 1 10).filter
          (fun n => IsTotientValue n ∧ ∀ y : ℕ, 0 < y → Nat.totient y = n → 11 ^ 2 ∣ y) =
        (Finset.Icc 1 9).filter
          (fun n => IsTotientValue n ∧ ∀ y : ℕ, 0 < y → Nat.totient y = n → 11 ^ 2 ∣ y) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨h1, h10⟩, hp⟩
      have hne : n ≠ 10 := fun h => h10_not (h ▸ hp)
      exact ⟨⟨h1, by omega⟩, hp⟩
    · rintro ⟨⟨h1, h9⟩, hp⟩
      exact ⟨⟨h1, by omega⟩, hp⟩
  rw [hfilt]

theorem VDiv_fiftyfour_three_step : VDiv 54 3 = VDiv 53 3 + 1 := by
  unfold VDiv
  classical
  have hw := IsDivisibleTotientWitness_nine_fiftyfour
  have h54 : IsTotientValue 54 ∧ ∀ y : ℕ, 0 < y → Nat.totient y = 54 → 3 ^ 2 ∣ y :=
    ⟨hw.1, fun y hy hphi => by simpa using hw.2 y hy hphi⟩
  have hnotmem : (54 : ℕ) ∉ (Finset.Icc 1 53).filter
      (fun n => IsTotientValue n ∧ ∀ y : ℕ, 0 < y → Nat.totient y = n → 3 ^ 2 ∣ y) := by
    simp only [Finset.mem_filter, Finset.mem_Icc]
    omega
  have hfilt :
      (Finset.Icc 1 54).filter
          (fun n => IsTotientValue n ∧ ∀ y : ℕ, 0 < y → Nat.totient y = n → 3 ^ 2 ∣ y) =
        insert 54 ((Finset.Icc 1 53).filter
          (fun n => IsTotientValue n ∧ ∀ y : ℕ, 0 < y → Nat.totient y = n → 3 ^ 2 ∣ y)) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert]
    constructor
    · rintro ⟨⟨h1, h2⟩, hp⟩
      by_cases hn54 : n = 54
      · exact Or.inl hn54
      · exact Or.inr ⟨⟨h1, by omega⟩, hp⟩
    · rintro (rfl | ⟨⟨h1, h2⟩, hp⟩)
      · exact ⟨⟨by decide, by decide⟩, h54⟩
      · exact ⟨⟨h1, by omega⟩, hp⟩
  rw [hfilt, Finset.card_insert_of_notMem hnotmem]

theorem VDiv_fiftyfour_three_pos : 0 < VDiv 54 3 := by
  rw [VDiv_fiftyfour_three_step]
  omega

theorem VDiv_three_two_eq_two : VDiv 3 2 = VDiv 2 2 := by
  unfold VDiv
  classical
  have hfilt :
      (Finset.Icc 1 3).filter
          (fun n => IsTotientValue n ∧ ∀ y : ℕ, 0 < y → Nat.totient y = n → 2 ^ 2 ∣ y) =
        (Finset.Icc 1 2).filter
          (fun n => IsTotientValue n ∧ ∀ y : ℕ, 0 < y → Nat.totient y = n → 2 ^ 2 ∣ y) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨h1, h3⟩, hp⟩
      have hne : n ≠ 3 := fun h => IsTotientValue_neg (h ▸ hp.1)
      exact ⟨⟨h1, by omega⟩, hp⟩
    · rintro ⟨⟨h1, h2⟩, hp⟩
      exact ⟨⟨h1, by omega⟩, hp⟩
  rw [hfilt]

theorem VDiv_three_two_zero : VDiv 3 2 = 0 := by
  rw [VDiv_three_two_eq_two, VDiv_two_two_test]

theorem ExactPowDvd_pos : ExactPowDvd 2 2 12 := by
  unfold ExactPowDvd; decide

theorem ExactPowDvd_neg : ¬ ExactPowDvd 2 1 12 := by
  unfold ExactPowDvd; decide

theorem ExactPowDvd_not_dvd_neg : ¬ ExactPowDvd 2 3 12 := by
  unfold ExactPowDvd; decide

theorem ForcedCase1_pos : ForcedCase1 7 := by
  simpa using (ForcedCase1.step6 (K := ∅) (by simp) (by decide))

theorem ForcedCase1_13_pos : ForcedCase1 13 := by
  simpa using (ForcedCase1.step12 (K := ∅) (by simp) (by decide))

theorem ForcedCase1_43_pos : ForcedCase1 43 := by
  have hK : ∀ q ∈ ({7} : Finset ℕ), ForcedCase1 q := by
    intro q hq
    simp only [Finset.mem_singleton] at hq
    subst hq
    exact ForcedCase1_pos
  simpa using (ForcedCase1.step6 hK (by decide))

theorem ForcedCase1_neg : ¬ ForcedCase1 2 := by
  intro h
  generalize hn : (2 : ℕ) = n at h
  cases h <;> omega

theorem ForcedCase1_19_neg : ¬ ForcedCase1 19 := by
  intro h
  generalize hn : (19 : ℕ) = n at h
  cases h with
  | @step6 K hK _ =>
    rcases K.eq_empty_or_nonempty with rfl | ⟨q, hq⟩
    · simp at hn
    · have hq7 : 7 ≤ q := forcedCase1_ge_seven (hK q hq)
      have herase : 1 ≤ ∏ r ∈ K.erase q, r := Finset.one_le_prod fun r hr => by
        have := forcedCase1_ge_seven (hK r (Finset.mem_of_mem_erase hr)); omega
      have hprod : q * ∏ r ∈ K.erase q, r = ∏ r ∈ K, r := Finset.mul_prod_erase K id hq
      nlinarith
  | @step12 K _ _ =>
    omega

theorem ForcedCase2_pos : ForcedCase2 7 := by
  simpa using (ForcedCase2.step6 (K := ∅) (by simp) (by decide))

theorem ForcedCase2_19_pos : ForcedCase2 19 := by
  simpa using (ForcedCase2.step18 (K := ∅) (by simp) (by decide))

theorem ForcedCase2_43_pos : ForcedCase2 43 := by
  have hK : ∀ q ∈ ({7} : Finset ℕ), ForcedCase2 q := by
    intro q hq
    simp only [Finset.mem_singleton] at hq
    subst hq
    exact ForcedCase2_pos
  simpa using (ForcedCase2.step6 hK (by decide))

theorem ForcedCase2_neg : ¬ ForcedCase2 2 := by
  intro h
  generalize hn : (2 : ℕ) = n at h
  cases h <;> omega

theorem ForcedCase2_13_neg : ¬ ForcedCase2 13 := by
  intro h
  generalize hn : (13 : ℕ) = n at h
  cases h with
  | @step6 K hK _ =>
    rcases K.eq_empty_or_nonempty with rfl | ⟨q, hq⟩
    · simp at hn
    · have hq7 : 7 ≤ q := forcedCase2_ge_seven (hK q hq)
      have herase : 1 ≤ ∏ r ∈ K.erase q, r := Finset.one_le_prod fun r hr => by
        have := forcedCase2_ge_seven (hK r (Finset.mem_of_mem_erase hr)); omega
      have hprod : q * ∏ r ∈ K.erase q, r = ∏ r ∈ K, r := Finset.mul_prod_erase K id hq
      nlinarith
  | @step18 K _ _ =>
    omega

theorem Case1Certificate_pos : Nonempty Case1Certificate := ⟨sampleCase1Cert⟩

theorem Case1Certificate_neg : ¬ ∀ c : Case1Certificate, c.b0 = 0 := by
  intro h
  have := h sampleCase1Cert
  simp [sampleCase1Cert] at this

theorem Case1Certificate_two_chunks_disjoint_pos :
    Nonempty { c : Case1Certificate // c.chunks.card = 2 } := by
  refine ⟨⟨{
    ι := Bool
    decEq := inferInstance
    chunks := {false, true}
    chunkPrimes := fun b => if b then {43} else {7}
    pairwiseDisjoint := by
      intro a ha b hb hab
      cases a <;> cases b
      · exact absurd rfl hab
      · simp [Function.onFun]
      · simp [Function.onFun]
      · exact absurd rfl hab
    allForced := by
      intro c _ p hp
      cases c <;> simp only [Bool.false_eq_true, ↓reduceIte, Finset.mem_singleton] at hp <;> subst hp
      · exact ForcedCase1_pos
      · exact ForcedCase1_43_pos
    b0 := 5
    hb0 := by decide
    bc := fun b => if b then 10 else 5
    hbc := by
      intro c _
      cases c <;> simp
    p10 := 1
    q10 := 4
    hq10 := by decide
    hlog := by decide
  }, by decide⟩⟩

theorem Case1Certificate_overlap_disjoint_neg :
    (¬ ∃ (c : Case1Certificate) (i j : c.ι),
      i ∈ c.chunks ∧ j ∈ c.chunks ∧ i ≠ j ∧
        c.chunkPrimes i = {7} ∧ c.chunkPrimes j = {7}) ∧
    ¬ Set.PairwiseDisjoint (({false, true} : Finset Bool) : Set Bool)
        (fun _ : Bool => ({7} : Finset ℕ)) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨c, i, j, hi, hj, hne, hpi, hpj⟩
    have hd : Disjoint (c.chunkPrimes i) (c.chunkPrimes j) := c.pairwiseDisjoint hi hj hne
    rw [hpi, hpj] at hd
    exact Finset.disjoint_left.1 hd (Finset.mem_singleton_self 7) (Finset.mem_singleton_self 7)
  · intro h
    have hd : Disjoint ({7} : Finset ℕ) ({7} : Finset ℕ) :=
      @h false (by simp) true (by simp) (by decide)
    exact Finset.disjoint_left.1 hd (Finset.mem_singleton_self 7) (Finset.mem_singleton_self 7)

theorem Case1Certificate_disjoint_neg :
    ¬ ∃ (c : Case1Certificate) (i j : c.ι),
      i ∈ c.chunks ∧ j ∈ c.chunks ∧ i ≠ j ∧ 7 ∈ c.chunkPrimes i ∧ 7 ∈ c.chunkPrimes j := by
  rintro ⟨c, i, j, hi, hj, hne, h7i, h7j⟩
  exact Finset.disjoint_left.1 (c.pairwiseDisjoint hi hj hne) h7i h7j

theorem Case1Certificate_digits_pos : Case1Certificate.digits sampleCase1Cert = 1 := by decide

theorem Case1Certificate_digits_chunk_test :
    Case1Certificate.digits sampleCase1CertChunk = 2 := by
  simp [Case1Certificate.digits, sampleCase1CertChunk]

theorem Case1Certificate_digits_neg : Case1Certificate.digits sampleCase1Cert ≠ 0 := by decide

theorem Case2Certificate_pos : Nonempty Case2Certificate := ⟨sampleCase2Cert⟩

theorem Case2Certificate_neg : ¬ ∀ c : Case2Certificate, c.b0 = 0 := by
  intro h
  have := h sampleCase2Cert
  simp [sampleCase2Cert] at this

theorem Case2Certificate_two_chunks_disjoint_pos :
    Nonempty { c : Case2Certificate // c.chunks.card = 2 } := by
  refine ⟨⟨{
    ι := Bool
    decEq := inferInstance
    chunks := {false, true}
    chunkPrimes := fun b => if b then {19} else {7}
    pairwiseDisjoint := by
      intro a ha b hb hab
      cases a <;> cases b
      · exact absurd rfl hab
      · simp [Function.onFun]
      · simp [Function.onFun]
      · exact absurd rfl hab
    allForced := by
      intro c _ p hp
      cases c <;> simp only [Bool.false_eq_true, ↓reduceIte, Finset.mem_singleton] at hp <;> subst hp
      · exact ForcedCase2_pos
      · exact ForcedCase2_19_pos
    b0 := 6
    hb0 := by decide
    bc := fun b => if b then 8 else 5
    hbc := by
      intro c _
      cases c <;> simp
    p10 := 1
    q10 := 4
    hq10 := by decide
    hlog := by decide
  }, by decide⟩⟩

theorem Case2Certificate_disjoint_neg :
    ¬ ∃ (c : Case2Certificate) (i j : c.ι),
      i ∈ c.chunks ∧ j ∈ c.chunks ∧ i ≠ j ∧ 7 ∈ c.chunkPrimes i ∧ 7 ∈ c.chunkPrimes j := by
  rintro ⟨c, i, j, hi, hj, hne, h7i, h7j⟩
  exact Finset.disjoint_left.1 (c.pairwiseDisjoint hi hj hne) h7i h7j

theorem Case2Certificate_digits_pos : Case2Certificate.digits sampleCase2Cert = 1 := by decide

theorem Case2Certificate_digits_chunk_test :
    Case2Certificate.digits sampleCase2CertChunk = 2 := by
  simp [Case2Certificate.digits, sampleCase2CertChunk]

theorem Case2Certificate_digits_neg : Case2Certificate.digits sampleCase2Cert ≠ 0 := by decide

theorem CarmichaelBoundCertificate_pos : Nonempty CarmichaelBoundCertificate := ⟨sampleBoundCert⟩

theorem CarmichaelBoundCertificate_neg : ¬ ∀ c : CarmichaelBoundCertificate, c.case1.b0 = 0 := by
  intro h
  have := h sampleBoundCert
  simp [sampleBoundCert, sampleCase1Cert] at this

theorem CarmichaelBoundCertificate_digits_pos :
    CarmichaelBoundCertificate.digits sampleBoundCert = 1 := sampleBoundCert_digits

theorem CarmichaelBoundCertificate_digits_min_left :
    CarmichaelBoundCertificate.digits sampleBoundCertLeftMin = 1 ∧
      sampleBoundCertLeftMin.case2.digits = 2 := by
  simp [CarmichaelBoundCertificate.digits, Case1Certificate.digits, Case2Certificate.digits,
    sampleBoundCertLeftMin, sampleCase1Cert, sampleCase2CertChunk]

theorem CarmichaelBoundCertificate_digits_min_right :
    CarmichaelBoundCertificate.digits sampleBoundCertRightMin = 1 ∧
      sampleBoundCertRightMin.case1.digits = 2 := by
  simp [CarmichaelBoundCertificate.digits, Case1Certificate.digits, Case2Certificate.digits,
    sampleBoundCertRightMin, sampleCase1CertChunk, sampleCase2Cert]

theorem CarmichaelBoundCertificate_digits_chunk_both :
    CarmichaelBoundCertificate.digits sampleBoundCertChunkBoth = 2 := by
  simp [CarmichaelBoundCertificate.digits, Case1Certificate.digits, Case2Certificate.digits,
    sampleBoundCertChunkBoth, sampleCase1CertChunk, sampleCase2CertChunk]

theorem CarmichaelBoundCertificate_digits_neg :
    CarmichaelBoundCertificate.digits sampleBoundCert ≠ 0 := by decide

theorem ValConstraint_pos : Nonempty ValConstraint := ⟨⟨2, 2, true⟩⟩

theorem ValConstraint_neg : ¬ ∀ c : ValConstraint, c.p = 0 := by
  intro h
  have := h ⟨2, 2, true⟩
  simp at this

theorem ValConstraint_holds_pos : ValConstraint.holds ⟨2, 2, true⟩ 12 := by
  exact ⟨Nat.prime_two, by simp [ExactPowDvd]⟩

theorem ValConstraint_holds_neg : ¬ ValConstraint.holds ⟨2, 3, true⟩ 12 := by
  rintro ⟨_, h⟩
  simp [ExactPowDvd] at h

theorem ValConstraint_holds_lower_pos : ValConstraint.holds ⟨2, 1, false⟩ 4 := by
  exact ⟨Nat.prime_two, by simp⟩

theorem ValConstraint_holds_lower_neg : ¬ ValConstraint.holds ⟨2, 3, false⟩ 4 := by
  rintro ⟨_, h⟩
  simp at h

theorem ValConstraint_holds_exact_neg : ¬ ValConstraint.holds ⟨2, 1, true⟩ 4 := by
  rintro ⟨_, h⟩
  simp [ExactPowDvd] at h

theorem ValConstraint_holds_composite_lower_neg : ¬ ValConstraint.holds ⟨4, 1, false⟩ 4 := by
  rintro ⟨hp, _⟩
  exact absurd hp (by decide)

theorem ValConstraint_holds_composite_exact_neg : ¬ ValConstraint.holds ⟨4, 1, true⟩ 4 := by
  rintro ⟨hp, _⟩
  exact absurd hp (by decide)

theorem isK10Root_pos : isK10Root 2 2 2 := by
  unfold isK10Root; decide

theorem isK10Root_asym_3_2_pos : isK10Root 2 3 2 := by
  unfold isK10Root; decide

theorem isK10Root_asym_2_3_neg : ¬ isK10Root 2 2 3 := by
  unfold isK10Root; decide

theorem isK10Root_a_lt_two_neg : ¬ isK10Root 2 1 2 := by
  unfold isK10Root; decide

theorem isK10Root_b_lt_two_neg : ¬ isK10Root 2 2 1 := by
  unfold isK10Root; decide

theorem isK10Root_neg : ¬ isK10Root 1 2 2 := by
  unfold isK10Root; decide

theorem K10DescentTree_pos : K10DescentTree [] 0 := by
  exact K10DescentTree.closed [] 0 ∅ (fun _ => 1) (by simp) (by simp)

theorem K10DescentTree_nonempty_closed_pos : K10DescentTree [⟨2, 5, false⟩] 1 := by
  refine K10DescentTree.closed [⟨2, 5, false⟩] 1 {2} (fun _ => 5) ?_ (by decide)
  intro p hp
  simp only [Finset.mem_singleton] at hp
  subst hp
  exact ⟨by decide, false, by simp⟩

theorem K10DescentTree_forceFive_root22 :
    K10DescentTree [⟨2, 2, true⟩, ⟨5, 2, true⟩] 2 := by
  refine K10DescentTree.forceFive [⟨2, 2, true⟩, ⟨5, 2, true⟩] 2 {5} (fun _ => 2) 1 1 11
    (by simp) ?_ (Or.inl (by decide)) (fun _ _ _ _ _ _ => one_dvd _) (by decide) ?_ ?_
  · intro q hq
    simp only [Finset.mem_singleton] at hq
    subst hq
    exact ⟨by decide, by simp⟩
  · simp
    decide
  · refine K10DescentTree.closed (⟨11, 1, false⟩ :: [⟨2, 2, true⟩, ⟨5, 2, true⟩]) 2
      {2, 5, 11} (fun p => if p = 11 then 1 else 2) ?_ (by decide)
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨by decide, true, by simp⟩
    · exact ⟨by decide, true, by simp⟩
    · exact ⟨by decide, false, by simp⟩

theorem K10DescentTree_forceFive_root32 :
    K10DescentTree [⟨2, 3, true⟩, ⟨5, 2, true⟩] 2 := by
  refine K10DescentTree.forceFive [⟨2, 3, true⟩, ⟨5, 2, true⟩] 2 {5} (fun _ => 2) 1 1 11
    (by simp) ?_ (Or.inl (by decide)) (fun _ _ _ _ _ _ => one_dvd _) (by decide) ?_ ?_
  · intro q hq
    simp only [Finset.mem_singleton] at hq
    subst hq
    exact ⟨by decide, by simp⟩
  · simp
    decide
  · refine K10DescentTree.closed (⟨11, 1, false⟩ :: [⟨2, 3, true⟩, ⟨5, 2, true⟩]) 2
      {2, 5, 11} (fun p => if p = 2 then 3 else if p = 5 then 2 else 1) ?_ (by decide)
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨by decide, true, by simp⟩
    · exact ⟨by decide, true, by simp⟩
    · exact ⟨by decide, false, by simp⟩

theorem K10DescentTree_forceTwo_pos :
    K10DescentTree [⟨2, 1, true⟩, ⟨31, 1, true⟩] 2 := by
  refine K10DescentTree.forceTwo [⟨2, 1, true⟩, ⟨31, 1, true⟩] 2 {2, 31} (fun _ => 1) 1 1 7
    (by simp) ?_ (Or.inl (by decide)) (fun _ _ _ _ _ _ => one_dvd _) (by decide) ?_ ?_
  · intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl <;> exact ⟨by decide, by simp⟩
  · rw [Finset.prod_pair (by decide : (2 : ℕ) ≠ 31)]
    simp only [pow_one, one_mul]
    rw [Nat.totient_mul (by decide : Nat.Coprime 2 31),
      Nat.totient_prime Nat.prime_two, Nat.totient_prime (by decide : Nat.Prime 31)]
  · refine K10DescentTree.closed (⟨7, 1, false⟩ :: [⟨2, 1, true⟩, ⟨31, 1, true⟩]) 2
      {7, 31} (fun _ => 1) ?_ ?_
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · exact ⟨by decide, false, by simp⟩
      · exact ⟨by decide, true, by simp⟩
    · rw [Finset.prod_pair (by decide : (7 : ℕ) ≠ 31)]
      decide

theorem K10DescentTree_powerSplit_pos :
    K10DescentTree [⟨2, 2, true⟩, ⟨5, 2, false⟩] 2 := by
  refine K10DescentTree.powerSplit [⟨2, 2, true⟩, ⟨5, 2, false⟩] 2 5 2 (by simp) ?_ ?_
  · refine K10DescentTree.forceFive
      (⟨5, 2, true⟩ :: [⟨2, 2, true⟩, ⟨5, 2, false⟩]) 2 {5} (fun _ => 2) 1 1 11
      (by simp) ?_ (Or.inl (by decide)) (fun _ _ _ _ _ _ => one_dvd _) (by decide) ?_ ?_
    · intro q hq
      simp only [Finset.mem_singleton] at hq
      subst hq
      exact ⟨by decide, by simp⟩
    · simp only [Finset.prod_singleton, one_mul]
      rw [Nat.totient_prime_pow (by decide : Nat.Prime 5) (by decide)]
      decide
    · refine K10DescentTree.closed
        (⟨11, 1, false⟩ :: ⟨5, 2, true⟩ :: [⟨2, 2, true⟩, ⟨5, 2, false⟩]) 2
        {2, 5, 11} (fun p => if p = 11 then 1 else 2) ?_ (by decide)
      intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · exact ⟨by decide, true, by simp⟩
      · exact ⟨by decide, true, by simp⟩
      · exact ⟨by decide, false, by simp⟩
  · refine K10DescentTree.closed
      (⟨5, 3, false⟩ :: [⟨2, 2, true⟩, ⟨5, 2, false⟩]) 2 {5} (fun _ => 3) ?_ ?_
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst hp
      exact ⟨by decide, false, by simp⟩
    · simp only [Finset.prod_singleton]
      decide

theorem K10DescentTree_lemmaCFive_pos :
    K10DescentTree [⟨2, 2, true⟩, ⟨5, 1, true⟩, ⟨13, 1, true⟩] 2 := by
  refine K10DescentTree.lemmaCFive
    [⟨2, 2, true⟩, ⟨5, 1, true⟩, ⟨13, 1, true⟩] 2 {5, 13} (fun _ => 1) 1 2 {3, 7}
    (by simp) ?_ (Or.inl (by decide)) (fun _ _ _ _ _ _ => one_dvd _) ?_ ?_ ?_
  · intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl <;> exact ⟨by decide, by simp⟩
  · intro P hP
    simp only [Finset.mem_insert, Finset.mem_singleton] at hP
    rcases hP with rfl | rfl <;> exact ⟨by decide, by decide⟩
  · rw [Finset.prod_pair (by decide : (3 : ℕ) ≠ 7),
      Finset.prod_pair (by decide : (5 : ℕ) ≠ 13)]
    simp only [pow_one, one_mul]
    rw [Nat.totient_mul (by decide : Nat.Coprime 5 13),
      Nat.totient_prime (by decide : Nat.Prime 5),
      Nat.totient_prime (by decide : Nat.Prime 13)]
    decide
  · intro P hP
    simp only [Finset.mem_insert, Finset.mem_singleton] at hP
    rcases hP with rfl | rfl
    · refine K10DescentTree.closed
        (⟨3, 1, false⟩ :: [⟨2, 2, true⟩, ⟨5, 1, true⟩, ⟨13, 1, true⟩]) 2
        {2, 3, 5, 13} (fun p => if p = 2 then 2 else 1) ?_ (by decide)
      intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · exact ⟨by decide, true, by simp⟩
      · exact ⟨by decide, false, by simp⟩
      · exact ⟨by decide, true, by simp⟩
      · exact ⟨by decide, true, by simp⟩
    · refine K10DescentTree.closed
        (⟨7, 1, false⟩ :: [⟨2, 2, true⟩, ⟨5, 1, true⟩, ⟨13, 1, true⟩]) 2
        {2, 7, 5, 13} (fun p => if p = 2 then 2 else 1) ?_ (by decide)
      intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · exact ⟨by decide, true, by simp⟩
      · exact ⟨by decide, false, by simp⟩
      · exact ⟨by decide, true, by simp⟩
      · exact ⟨by decide, true, by simp⟩

theorem K10DescentTree_lemmaCTwo_pos :
    K10DescentTree [⟨2, 2, true⟩, ⟨31, 1, true⟩] 2 := by
  refine K10DescentTree.lemmaCTwo
    [⟨2, 2, true⟩, ⟨31, 1, true⟩] 2 {2, 31} (fun q => if q = 2 then 2 else 1) 1 1 {3, 7}
    (by simp) ?_ (Or.inl (by decide)) (fun _ _ _ _ _ _ => one_dvd _) ?_ ?_ ?_
  · intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl <;> exact ⟨by decide, by simp⟩
  · intro P hP
    simp only [Finset.mem_insert, Finset.mem_singleton] at hP
    rcases hP with rfl | rfl <;> exact ⟨by decide, by decide⟩
  · rw [Finset.prod_pair (by decide : (3 : ℕ) ≠ 7),
      Finset.prod_pair (by decide : (2 : ℕ) ≠ 31)]
    have h2 : (if (2 : ℕ) = 2 then 2 else 1) = 2 := by decide
    have h31 : (if (31 : ℕ) = 2 then 2 else 1) = 1 := by decide
    rw [h2, h31]
    simp only [pow_one, one_mul]
    rw [Nat.totient_mul (by decide : Nat.Coprime (2 ^ 2) 31),
      Nat.totient_prime_pow Nat.prime_two (by decide),
      Nat.totient_prime (by decide : Nat.Prime 31)]
    decide
  · intro P hP
    simp only [Finset.mem_insert, Finset.mem_singleton] at hP
    rcases hP with rfl | rfl
    · refine K10DescentTree.closed
        (⟨3, 1, false⟩ :: [⟨2, 2, true⟩, ⟨31, 1, true⟩]) 2
        {2, 3, 31} (fun p => if p = 2 then 2 else 1) ?_ (by decide)
      intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · exact ⟨by decide, true, by simp⟩
      · exact ⟨by decide, false, by simp⟩
      · exact ⟨by decide, true, by simp⟩
    · refine K10DescentTree.closed
        (⟨7, 1, false⟩ :: [⟨2, 2, true⟩, ⟨31, 1, true⟩]) 2
        {2, 7, 31} (fun p => if p = 2 then 2 else 1) ?_ (by decide)
      intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · exact ⟨by decide, true, by simp⟩
      · exact ⟨by decide, false, by simp⟩
      · exact ⟨by decide, true, by simp⟩

theorem K10DescentTree_exact_non25_neg : ¬ K10DescentTree [⟨3, 1, true⟩] 1 := by
  intro h
  cases h with
  | closed _ _ P exp hP hge =>
    have hsub : P ⊆ {3} := by
      intro p hp
      rcases hP p hp with ⟨_, _, hmem⟩
      simp only [List.mem_singleton, ValConstraint.mk.injEq] at hmem
      simp [hmem.1]
    have hprod_le : (∏ p ∈ P, p ^ (exp p - 1) * (p - 1)) ≤ 2 := by
      rcases P.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
      · simp
      · have hPe : P = {3} := by
          apply Finset.Subset.antisymm hsub
          intro q hq
          simp only [Finset.mem_singleton] at hq
          have hp3 : p = 3 := by simpa using hsub hp
          subst hq; subst hp3; exact hp
        subst hPe
        rcases hP 3 (Finset.mem_singleton_self 3) with ⟨_, _, hmem⟩
        simp only [List.mem_singleton, ValConstraint.mk.injEq] at hmem
        simp [hmem.2.1]
    omega
  | forceFive _ _ D _ _ _ _ h5 hD _ _ _ _ _ =>
    rcases hD 5 h5 with ⟨_, hmem⟩
    simp at hmem
  | forceTwo _ _ D _ _ _ _ h2 hD _ _ _ _ _ =>
    rcases hD 2 h2 with ⟨_, hmem⟩
    simp at hmem
  | powerSplit _ _ _ _ hmem _ _ =>
    simp at hmem
  | lemmaCFive _ _ D _ _ _ _ h5 hD _ _ _ _ _ =>
    rcases hD 5 h5 with ⟨_, hmem⟩
    simp at hmem
  | lemmaCTwo _ _ D _ _ _ _ h2 hD _ _ _ _ _ =>
    rcases hD 2 h2 with ⟨_, hmem⟩
    simp at hmem

private lemma not_k10DescentTree_all_one {st : List ValConstraint} {K : ℕ}
    (h : K10DescentTree st K) (h1 : ∀ c ∈ st, c.p = 1) (hK : 1 ≤ K) : False := by
  induction h with
  | closed _ K' P exp hP hge =>
    have hprod_le : (∏ p ∈ P, p ^ (exp p - 1) * (p - 1)) ≤ 1 := by
      rcases P.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
      · simp
      · rcases hP p hp with ⟨_, exact, hmem⟩
        have hp1 : p = 1 := h1 ⟨p, exp p, exact⟩ hmem
        have hzero : p ^ (exp p - 1) * (p - 1) = 0 := by subst hp1; simp
        have hprod0 : (∏ q ∈ P, q ^ (exp q - 1) * (q - 1)) = 0 :=
          Finset.prod_eq_zero hp hzero
        omega
    have h10 : 10 ≤ 10 ^ K' := by
      calc 10 = 10 ^ 1 := by decide
        _ ≤ 10 ^ K' := Nat.pow_le_pow_right (by decide) hK
    omega
  | forceFive _ _ _ exp _ _ _ h5 hD _ _ _ _ _ _ =>
    rcases hD 5 h5 with ⟨_, hmem⟩
    have := h1 ⟨5, exp 5, true⟩ hmem
    dsimp at this
    omega
  | forceTwo _ _ _ exp _ _ _ h2 hD _ _ _ _ _ _ =>
    rcases hD 2 h2 with ⟨_, hmem⟩
    have := h1 ⟨2, exp 2, true⟩ hmem
    dsimp at this
    omega
  | powerSplit _ _ p k hmem _ _ ih_exact _ =>
    have hp1 : p = 1 := h1 ⟨p, k, false⟩ hmem
    refine ih_exact (fun c hc => ?_) hK
    simp only [List.mem_cons] at hc
    rcases hc with rfl | hc'
    · exact hp1
    · exact h1 c hc'
  | lemmaCFive _ _ _ exp _ _ _ h5 hD _ _ _ _ _ _ =>
    rcases hD 5 h5 with ⟨_, hmem⟩
    have := h1 ⟨5, exp 5, true⟩ hmem
    dsimp at this
    omega
  | lemmaCTwo _ _ _ exp _ _ _ h2 hD _ _ _ _ _ _ =>
    rcases hD 2 h2 with ⟨_, hmem⟩
    have := h1 ⟨2, exp 2, true⟩ hmem
    dsimp at this
    omega

theorem K10DescentTree_powerSplit_unclosable_neg : ¬ K10DescentTree [⟨1, 1, false⟩] 1 := by
  intro h
  refine not_k10DescentTree_all_one h ?_ le_rfl
  intro c hc
  simp only [List.mem_singleton] at hc
  subst hc
  rfl

theorem K10DescentTree_neg : ¬ K10DescentTree [] 1 := by
  intro h
  cases h with
  | closed _ _ P _ hP hge =>
    have hPe : P = ∅ := by
      ext p
      simp only [Finset.notMem_empty, iff_false]
      intro hp
      rcases hP p hp with ⟨_, _, hmem⟩
      simp at hmem
    subst hPe
    simp at hge
  | forceFive _ _ D _ _ _ _ h5 hD _ _ _ _ _ =>
    rcases hD 5 h5 with ⟨_, hmem⟩
    simp at hmem
  | forceTwo _ _ D _ _ _ _ h2 hD _ _ _ _ _ =>
    rcases hD 2 h2 with ⟨_, hmem⟩
    simp at hmem
  | powerSplit _ _ _ _ hmem _ _ =>
    simp at hmem
  | lemmaCFive _ _ D _ _ _ _ h5 hD _ _ _ _ _ =>
    rcases hD 5 h5 with ⟨_, hmem⟩
    simp at hmem
  | lemmaCTwo _ _ D _ _ _ _ h2 hD _ _ _ _ _ =>
    rcases hD 2 h2 with ⟨_, hmem⟩
    simp at hmem

theorem K10RungCertificate_pos : K10RungCertificate 0 := k10RungCert0

theorem K10RungCertificate_two_pos : K10RungCertificate 2 := by
  refine ⟨fun a b hr => ?_⟩
  rcases hr with ⟨ha, hb, hlt⟩
  have hb2 : b = 2 := by
    by_contra hne
    have hb3 : 3 ≤ b := by omega
    have h2 : 8 ≤ 2 ^ (a + 1) := by
      have : 2 ^ 3 ≤ 2 ^ (a + 1) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have h5 : 25 ≤ 5 ^ (b - 1) := by
      have : 5 ^ 2 ≤ 5 ^ (b - 1) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have : 200 ≤ 2 ^ (a + 1) * 5 ^ (b - 1) := by nlinarith
    omega
  subst hb2
  have ha3 : a = 2 ∨ a = 3 := by
    by_contra hne
    have ha4 : 4 ≤ a := by omega
    have h2 : 32 ≤ 2 ^ (a + 1) := by
      have : 2 ^ 5 ≤ 2 ^ (a + 1) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have h5eq : 5 ^ (2 - 1) = 5 := by decide
    rw [h5eq] at hlt
    omega
  rcases ha3 with rfl | rfl
  · exact K10DescentTree_forceFive_root22
  · exact K10DescentTree_forceFive_root32

theorem K10RungCertificate_root22_proj (h : K10RungCertificate 4) :
    K10DescentTree [⟨2, 2, true⟩, ⟨5, 2, true⟩] 4 :=
  h.trees 2 2 (by unfold isK10Root; decide)

theorem K10RungCertificate_neg : ¬ ∀ K : ℕ, K10RungCertificate K → K = 1 := by
  intro h
  have := h 0 k10RungCert0
  omega

theorem ceilDiv_pos : ceilDiv 5 2 = 3 := by decide

theorem ceilDiv_exact_test : ceilDiv 4 2 = 2 := by decide

theorem ceilDiv_zero_test : ceilDiv 5 0 = 0 := by decide

theorem ceilDiv_neg : ceilDiv 5 2 ≠ 2 := by decide

theorem listCeilSum_pos : listCeilSum 5 [2, 3] = 5 := by decide

theorem listCeilSum_nil_test : listCeilSum 5 [] = 0 := by decide

theorem listCeilSum_neg : listCeilSum 5 [2, 3] ≠ 0 := by decide

theorem atanhPoly_pos : atanhPoly 0 0 = 0 := by
  simp [atanhPoly]

theorem atanhPoly_two_half_test : atanhPoly 2 (1 / 2 : ℝ) = 13 / 12 := by
  norm_num [atanhPoly, Finset.sum_range_succ]

theorem atanhPoly_neg : atanhPoly 1 (1 / 2 : ℝ) ≠ 0 := by
  norm_num [atanhPoly]

theorem CarmichaelConjecture_pos (h : ∀ x : ℕ, ¬ IsCarmichaelCounterexample x) :
    CarmichaelConjecture := h

theorem CarmichaelConjecture_neg (x : ℕ) (hx : IsCarmichaelCounterexample x) :
    ¬ CarmichaelConjecture := fun h => h x hx

theorem NoCase1CarmichaelCounterexample_pos
    (h : ∀ x : ℕ, ¬ (IsCarmichaelCounterexample x ∧ ¬ 27 ∣ x)) :
    NoCase1CarmichaelCounterexample := h

theorem NoCase1CarmichaelCounterexample_neg (x : ℕ)
    (hx : IsCarmichaelCounterexample x) (h27 : ¬ 27 ∣ x) :
    ¬ NoCase1CarmichaelCounterexample := fun h => h x ⟨hx, h27⟩

theorem NoCase2CarmichaelCounterexample_pos
    (h : ∀ x : ℕ, ¬ (IsCarmichaelCounterexample x ∧ 27 ∣ x)) :
    NoCase2CarmichaelCounterexample := h

theorem NoCase2CarmichaelCounterexample_neg (x : ℕ)
    (hx : IsCarmichaelCounterexample x) (h27 : 27 ∣ x) :
    ¬ NoCase2CarmichaelCounterexample := fun h => h x ⟨hx, h27⟩

theorem NoCase2bCarmichaelCounterexample_pos
    (h : ∀ x : ℕ, ¬ (IsCarmichaelCounterexample x ∧ 81 ∣ x)) :
    NoCase2bCarmichaelCounterexample := h

theorem NoCase2bCarmichaelCounterexample_neg (x : ℕ)
    (hx : IsCarmichaelCounterexample x) (h81 : 81 ∣ x) :
    ¬ NoCase2bCarmichaelCounterexample := fun h => h x ⟨hx, h81⟩

theorem NoPomeranceNumber_pos
    (h : ∀ x : ℕ, ¬ (0 < x ∧ ∀ p : ℕ, Nat.Prime p → (p - 1) ∣ Nat.totient x → p ^ 2 ∣ x)) :
    NoPomeranceNumber := h

theorem NoPomeranceNumber_neg (x : ℕ) (hx : 0 < x)
    (hpom : ∀ p : ℕ, Nat.Prime p → (p - 1) ∣ Nat.totient x → p ^ 2 ∣ x) :
    ¬ NoPomeranceNumber := fun h => h x ⟨hx, hpom⟩

theorem PomeranceConjectureFails_pos
    (h : ¬ (∀ S : Finset ℕ, S.Nonempty → (∀ q ∈ S, Nat.Prime q) →
      ∃ p : ℕ, Nat.Prime p ∧ p ∉ S ∧ (p - 1) ∣ ∏ q ∈ S, q * (q - 1))) :
    PomeranceConjectureFails := h

theorem PomeranceConjectureFails_neg
    (h : ∀ S : Finset ℕ, S.Nonempty → (∀ q ∈ S, Nat.Prime q) →
      ∃ p : ℕ, Nat.Prime p ∧ p ∉ S ∧ (p - 1) ∣ ∏ q ∈ S, q * (q - 1)) :
    ¬ PomeranceConjectureFails := fun hf => hf h

theorem ExistsK6DivisibleTotientWitness_pos (m : ℕ) (hm : IsDivisibleTotientWitness 6 m) :
    ExistsK6DivisibleTotientWitness := ⟨m, hm⟩

theorem ExistsK6DivisibleTotientWitness_neg (h : ∀ m : ℕ, ¬ IsDivisibleTotientWitness 6 m) :
    ¬ ExistsK6DivisibleTotientWitness := by
  rintro ⟨m, hm⟩
  exact h m hm

theorem NoK10DivisibleTotientWitness_pos (h : ∀ m : ℕ, ¬ IsDivisibleTotientWitness 10 m) :
    NoK10DivisibleTotientWitness := h

theorem NoK10DivisibleTotientWitness_neg (m : ℕ) (hm : IsDivisibleTotientWitness 10 m) :
    ¬ NoK10DivisibleTotientWitness := fun h => h m hm

/-! ## Section 2: Ordinary Hypothesis-Satisfiability Witnesses (All 44 Substantive-Premise Theorems) -/

theorem totient_even_of_ge_three_nonvacuous :
    ∃ (n : ℕ) (_ : 3 ≤ n), True := ⟨3, le_rfl, trivial⟩

theorem totient_two_mul_odd_nonvacuous :
    ∃ (n : ℕ) (_ : Odd n), True := ⟨1, ⟨0, rfl⟩, trivial⟩

theorem dvd_rad_of_mem_primeFactors_nonvacuous :
    ∃ (n : ℕ) (p : ℕ) (_ : p ∈ n.primeFactors), True :=
  ⟨2, 2, Nat.mem_primeFactors.2 ⟨Nat.prime_two, dvd_rfl, by decide⟩, trivial⟩

theorem totient_mul_of_primes_dvd_nonvacuous :
    ∃ (m : ℕ) (z : ℕ) (_ : ∀ (p : ℕ), Nat.Prime p → p ∣ m → p ∣ z), True :=
  ⟨1, 1, fun _ hp hd => absurd (Nat.dvd_one.1 hd) hp.ne_one, trivial⟩

theorem totient_div_of_dvd_div_rad_nonvacuous :
    ∃ (w : ℕ) (e : ℕ) (_ : 0 < w) (_ : e ∣ w / rad w), True :=
  ⟨1, 1, by decide, one_dvd _, trivial⟩

theorem digit_bound_of_bit_sum_nonvacuous.{u} :
    ∃ (ι : Type u) (x : ℕ) (B : ℕ) (b0 : ℕ) (p10 : ℕ) (q10 : ℕ) (chunks : Finset ι)
      (G : ι → ℕ) (bc : ι → ℕ) (_ : 0 < x) (_ : B * ∏ c ∈ chunks, G c ^ 2 ∣ x)
      (_ : 2 ^ b0 ≤ B) (_ : ∀ c ∈ chunks, 2 ^ bc c ≤ G c ^ 2) (_ : 0 < q10)
      (_ : 10 ^ p10 < 2 ^ q10), True :=
  ⟨PEmpty, 36, 36, 5, 1, 4, ∅, fun e => e.elim, fun e => e.elim,
    by decide, by simp, by decide, by simp, by decide, by decide, trivial⟩

theorem digit_bound_strict_of_bit_sum_nonvacuous.{u} :
    ∃ (ι : Type u) (x : ℕ) (B : ℕ) (b0 : ℕ) (p10 : ℕ) (q10 : ℕ) (chunks : Finset ι)
      (G : ι → ℕ) (bc : ι → ℕ) (_ : 0 < x) (_ : B * ∏ c ∈ chunks, G c ^ 2 ∣ x)
      (_ : 2 ^ b0 ≤ B) (_ : ∀ c ∈ chunks, 2 ^ bc c ≤ G c ^ 2) (_ : 0 < q10)
      (_ : 10 ^ p10 < 2 ^ q10) (_ : 0 < p10 * (b0 + ∑ c ∈ chunks, bc c) / q10), True :=
  ⟨PEmpty, 36, 36, 5, 1, 4, ∅, fun e => e.elim, fun e => e.elim,
    by decide, by simp, by decide, by simp, by decide, by decide, by simp, trivial⟩

theorem prime_of_lucas_witnesses_nonvacuous :
    ∃ (p : ℕ) (_ : 2 ≤ p)
      (_ : ∀ (q : ℕ), Nat.Prime q → q ∣ p - 1 → ∃ (a : ℕ), a ^ (p - 1) % p = 1 ∧ a ^ ((p - 1) / q) % p ≠ 1),
      True := by
  refine ⟨2, le_rfl, fun q hq hd => ?_, trivial⟩
  exact absurd (Nat.dvd_one.1 hd) hq.ne_one

theorem totient_factorization_eq_nonvacuous :
    ∃ (n : ℕ) (p : ℕ) (_ : n ≠ 0) (_ : Nat.Prime p), True :=
  ⟨2, 2, by decide, Nat.prime_two, trivial⟩

theorem prime_dvd_totient_iff_nonvacuous :
    ∃ (n : ℕ) (p : ℕ) (_ : n ≠ 0) (_ : Nat.Prime p), True :=
  ⟨2, 2, by decide, Nat.prime_two, trivial⟩

theorem erdos_1958_totient_fiber_eq_nonvacuous :
    ∃ (m : ℕ) (k : ℕ) (q : ℕ) (y : ℕ) (_ : 0 < m) (_ : 0 < k) (_ : Nat.Prime q)
      (_ : k * m + 1 < q) (_ : Nat.Prime (1 + k * q))
      (_ : ∀ (j : ℕ), j ∣ k * m → j ≠ k → ¬ Nat.Prime (1 + j * q)), True := by
  refine ⟨1, 2, 5, 11, by decide, by decide, by decide, by decide, by decide, ?_, trivial⟩
  intro j hjd hjne
  have hle : j ≤ 2 := Nat.le_of_dvd (by decide) hjd
  have hj : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases hj with rfl | rfl | rfl <;> simp_all
  decide

theorem exactPowDvd_or_succ_pow_dvd_nonvacuous :
    ∃ (p : ℕ) (a : ℕ) (x : ℕ) (_ : p ^ a ∣ x), True :=
  ⟨2, 2, 12, by decide, trivial⟩

theorem exactPowDvd_factorization_nonvacuous :
    ∃ (p : ℕ) (x : ℕ) (_ : Nat.Prime p) (_ : 0 < x), True :=
  ⟨2, 4, Nat.prime_two, by decide, trivial⟩

theorem coprime_div_of_exactPowDvd_nonvacuous :
    ∃ (p : ℕ) (a : ℕ) (x : ℕ) (_ : Nat.Prime p) (_ : ExactPowDvd p a x), True :=
  ⟨2, 2, 12, Nat.prime_two, ExactPowDvd_pos, trivial⟩

theorem unitary_of_exactPowDvd_finset_nonvacuous :
    ∃ (D : Finset ℕ) (exp : ℕ → ℕ) (x : ℕ)
      (_ : ∀ p ∈ D, Nat.Prime p ∧ ExactPowDvd p (exp p) x), True :=
  ⟨∅, fun _ => 0, 1, by simp, trivial⟩

theorem totient_prod_primes_nonvacuous :
    ∃ (S : Finset ℕ) (_ : ∀ P ∈ S, Nat.Prime P), True :=
  ⟨∅, by simp, trivial⟩

theorem not_totient_odd_gt_one_nonvacuous :
    ∃ (n : ℕ) (m : ℕ) (_ : Odd m) (_ : 1 < m), True :=
  ⟨1, 3, ⟨1, rfl⟩, by decide, trivial⟩

theorem k10_nonroot_closed_nonvacuous :
    ∃ (K : ℕ) (a : ℕ) (b : ℕ) (x : ℕ) (_ : 0 < x) (_ : 2 ≤ a) (_ : 2 ≤ b)
      (_ : 2 ^ a ∣ x) (_ : 5 ^ b ∣ x) (_ : ¬ isK10Root K a b), True :=
  ⟨1, 2, 2, 100, by decide, le_rfl, le_rfl, by decide, by decide, isK10Root_neg, trivial⟩

theorem one_sub_sum_le_prod_one_sub_nonvacuous.{u} :
    ∃ (α : Type u) (inst : DecidableEq α) (S : Finset α) (u : α → ℝ)
      (_ : ∀ i ∈ S, 0 ≤ u i) (_ : ∀ i ∈ S, u i ≤ 1), True :=
  ⟨PEmpty, inferInstance, ∅, fun e => e.elim, by simp, by simp, trivial⟩

theorem totient_forcedDivisor_eq_real_nonvacuous :
    ∃ (b : ℕ) (S : Finset ℕ) (_ : b = 36 ∨ b = 108) (_ : ∀ p ∈ S, Nat.Prime p ∧ 5 ≤ p), True :=
  ⟨36, ∅, Or.inl rfl, by simp, trivial⟩

theorem totient_value_gt_of_forced_primes_nonvacuous :
    ∃ (D : ℕ) (b : ℕ) (x : ℕ) (S : Finset ℕ) (_ : 0 < x) (_ : b = 36 ∨ b = 108)
      (_ : ∀ p ∈ S, Nat.Prime p ∧ 5 ≤ p) (_ : b * ∏ p ∈ S, p ^ 2 ∣ x)
      (_ : 6 * 10 ^ D ≤ b * ∏ p ∈ S, p ^ 2) (_ : ∑ p ∈ S, (1 : ℝ) / (p : ℝ) < 1 / 2), True :=
  ⟨0, 36, 36, ∅, by decide, Or.inl rfl, by simp, by simp, by simp, by norm_num, trivial⟩

theorem totient_mul_of_prime_dvd_nonvacuous :
    ∃ (u : ℕ) (z : ℕ) (_ : 0 < u) (_ : 0 < z)
      (_ : ∀ (p : ℕ), Nat.Prime p → p ∣ u → p ∣ z), True :=
  ⟨1, 1, by decide, by decide, fun _ hp hd => absurd (Nat.dvd_one.1 hd) hp.ne_one, trivial⟩

theorem totient_pow_mul_eq_nonvacuous :
    ∃ (a : ℕ) (t : ℕ) (r : ℕ) (_ : 0 < a) (_ : 1 ≤ t) (_ : 0 < r), True :=
  ⟨2, 1, 1, by decide, le_rfl, by decide, trivial⟩

theorem exists_max_pow_dvd_nonvacuous :
    ∃ (a : ℕ) (y : ℕ) (_ : 2 ≤ a) (_ : 0 < y) (_ : a ^ 2 ∣ y), True :=
  ⟨2, 4, le_rfl, by decide, dvd_rfl, trivial⟩

theorem ford_lemma_7_4_7_5_nonvacuous :
    ∃ (X : ℕ) (a : ℕ) (_ : 2 ≤ a), True :=
  ⟨4, 2, le_rfl, trivial⟩

theorem V_pos_nonvacuous :
    ∃ (X : ℕ) (_ : 1 ≤ X), True := ⟨1, le_rfl, trivial⟩

theorem V1_le_two_mul_V_div_nonvacuous :
    ∃ (a₁ : ℕ) (a₂ : ℕ) (_ : 2 ≤ a₁) (_ : 2 ≤ a₂)
      (_ : ∀ (x : ℕ), IsCarmichaelCounterexample x → a₁ ^ 2 ∣ x ∨ a₂ ^ 2 ∣ x) (X : ℕ), True :=
  ⟨2, 2, le_rfl, le_rfl, fun _ hx => Or.inl (four_dvd_of_cc hx), 1, trivial⟩

theorem frequently_V1_div_V_lt_nonvacuous :
    ∃ (a₁ : ℕ) (a₂ : ℕ) (_ : 2 ≤ a₁) (_ : 2 ≤ a₂)
      (_ : ∀ (x : ℕ), IsCarmichaelCounterexample x → a₁ ^ 2 ∣ x ∨ a₂ ^ 2 ∣ x)
      (c : ℝ) (_ : (2 : ℝ) / ((min a₁ a₂ : ℕ) : ℝ) < c), True :=
  ⟨2, 2, le_rfl, le_rfl, fun _ hx => Or.inl (four_dvd_of_cc hx), 2, by norm_num, trivial⟩

theorem liminf_V1_div_V_le_two_div_min_nonvacuous :
    ∃ (a₁ : ℕ) (a₂ : ℕ) (_ : 2 ≤ a₁) (_ : 2 ≤ a₂)
      (_ : ∀ (x : ℕ), IsCarmichaelCounterexample x → a₁ ^ 2 ∣ x ∨ a₂ ^ 2 ∣ x), True :=
  ⟨2, 2, le_rfl, le_rfl, fun _ hx => Or.inl (four_dvd_of_cc hx), trivial⟩

theorem corollary_value_and_density_transfer_nonvacuous :
    ∃ (H : ℕ) (S₁ : Finset ℕ) (S₂ : Finset ℕ)
      (_ : ∀ p ∈ S₁, ForcedCase1 p) (_ : ∀ p ∈ S₂, ForcedCase2 p)
      (_ : 6 * 10 ^ (2 * H) < 36 * ∏ p ∈ S₁, p ^ 2)
      (_ : 12 * 10 ^ (2 * H) < 108 * ∏ p ∈ S₂, p ^ 2)
      (_ : ∑ p ∈ S₁, (1 : ℝ) / (p : ℝ) < 1 / 2)
      (_ : ∑ p ∈ S₂, (1 : ℝ) / (p : ℝ) < 1 / 2), True :=
  ⟨0, ∅, ∅, by simp, by simp, by simp, by simp, by norm_num, by norm_num, trivial⟩

theorem inv_le_ceilDiv_div_nonvacuous :
    ∃ (M : ℕ) (p : ℕ) (_ : 0 < M) (_ : 0 < p), True :=
  ⟨1, 1, by decide, by decide, trivial⟩

theorem sum_inv_le_ceilDiv_sum_nonvacuous :
    ∃ (S : Finset ℕ) (M : ℕ) (_ : 0 < M) (_ : ∀ p ∈ S, 0 < p), True :=
  ⟨∅, 1, by decide, by simp, trivial⟩

theorem finset_ceilSum_eq_listCeilSum_nonvacuous :
    ∃ (M : ℕ) (ps : List ℕ) (_ : ps.Nodup), True :=
  ⟨1, [], List.nodup_nil, trivial⟩

theorem sum_inv_toFinset_lt_of_listCeilSum_nonvacuous :
    ∃ (ps : List ℕ) (M : ℕ) (C : ℕ) (_ : 0 < M) (_ : ps.Nodup)
      (_ : ∀ p ∈ ps, 0 < p) (_ : listCeilSum M ps < C), True :=
  ⟨[], 1, 1, by decide, List.nodup_nil, by simp, by decide, trivial⟩

theorem sum_inv_le_card_div_min_nonvacuous :
    ∃ (B : Finset ℕ) (L : ℕ) (_ : 0 < L) (_ : ∀ p ∈ B, L ≤ p), True :=
  ⟨∅, 1, by decide, by simp, trivial⟩

theorem sum_powersetCard_prod_le_pow_nonvacuous.{u} :
    ∃ (α : Type u) (inst : DecidableEq α) (T : Finset α) (u : α → ℝ)
      (_ : ∀ s ∈ T, 0 ≤ u s) (j : ℕ), True :=
  ⟨PEmpty, inferInstance, ∅, fun e => e.elim, by simp, 0, trivial⟩

theorem sum_Icc_pow_le_div_one_sub_nonvacuous :
    ∃ (t : ℝ) (_ : 0 ≤ t) (_ : t < 1) (r : ℕ), True :=
  ⟨0, le_rfl, by norm_num, 1, trivial⟩

theorem sum_inv_additional_primes_le_nonvacuous :
    ∃ (T : Finset ℕ) (A : Finset ℕ) (Cmult : Finset ℕ) (r : ℕ)
      (_ : ∀ s ∈ T, 0 < s) (_ : ∀ c ∈ Cmult, 0 < c)
      (_ : ∀ P ∈ A, ∃ c ∈ Cmult, ∃ K ∈ T.powerset, 1 ≤ K.card ∧ K.card ≤ r ∧ P = c * ∏ s ∈ K, s + 1)
      (_ : ∑ s ∈ T, (1 : ℝ) / (s : ℝ) < 1), True :=
  ⟨∅, ∅, ∅, 1, by simp, by simp, by simp, by norm_num, trivial⟩

theorem reciprocal_sum_le_of_seed_decomposition_nonvacuous :
    ∃ (S : Finset ℕ) (T : Finset ℕ) (B_tail : Finset ℕ) (A : Finset ℕ) (Cmult : Finset ℕ)
      (L : ℕ) (r : ℕ) (t_hi : ℝ) (_ : S ⊆ T ∪ B_tail ∪ A) (_ : ∀ s ∈ T, 0 < s)
      (_ : 0 < L) (_ : ∀ p ∈ B_tail, L ≤ p) (_ : ∀ c ∈ Cmult, 0 < c)
      (_ : ∀ P ∈ A, ∃ c ∈ Cmult, ∃ K ∈ T.powerset, 1 ≤ K.card ∧ K.card ≤ r ∧ P = c * ∏ s ∈ K, s + 1)
      (_ : ∑ s ∈ T, (1 : ℝ) / (s : ℝ) ≤ t_hi) (_ : t_hi < 1), True :=
  ⟨∅, ∅, ∅, ∅, ∅, 1, 1, 0, by simp, by simp, by decide, by simp, by simp, by simp,
    by norm_num, by norm_num, trivial⟩

theorem reciprocal_sum_lt_half_of_seed_batch_nonvacuous :
    ∃ (S : Finset ℕ) (T : Finset ℕ) (B_tail : Finset ℕ) (A : Finset ℕ) (Cmult : Finset ℕ) (r : ℕ)
      (_ : S ⊆ T ∪ B_tail ∪ A) (_ : ∀ s ∈ T, 0 < s) (_ : ∀ p ∈ B_tail, 10 ^ 8 ≤ p)
      (_ : B_tail.card ≤ 10 ^ 6) (_ : Cmult = {6, 12} ∨ Cmult = {6, 18})
      (_ : ∀ P ∈ A, ∃ c ∈ Cmult, ∃ K ∈ T.powerset, 1 ≤ K.card ∧ K.card ≤ r ∧ P = c * ∏ s ∈ K, s + 1)
      (_ : ∑ s ∈ T, (1 : ℝ) / (s : ℝ) ≤ 1 / 3), True :=
  ⟨∅, ∅, ∅, ∅, {6, 12}, 1, by simp, by simp, by simp, by decide, Or.inl rfl, by simp,
    by norm_num, trivial⟩

theorem atanhPoly_le_log_ratio_nonvacuous :
    ∃ (x : ℝ) (_ : 0 ≤ x) (_ : x < 1) (N : ℕ), True :=
  ⟨0, le_rfl, by norm_num, 1, trivial⟩

theorem log_ratio_le_atanhPoly_add_nonvacuous :
    ∃ (x : ℝ) (_ : 0 ≤ x) (_ : x < 1) (N : ℕ), True :=
  ⟨0, le_rfl, by norm_num, 1, trivial⟩

theorem six_mul_ten_pow_lt_two_pow_of_margin_nonvacuous :
    ∃ (B : ℕ) (D : ℕ) (u : ℕ) (v : ℕ) (_ : 0 < u) (_ : 10 ^ u < 2 ^ v)
      (_ : (6 * D + 5) * v ≤ 6 * B * u), True :=
  ⟨4, 0, 1, 4, by decide, by decide, by decide, trivial⟩

theorem twelve_mul_ten_pow_lt_two_pow_of_margin_nonvacuous :
    ∃ (B : ℕ) (D : ℕ) (u : ℕ) (v : ℕ) (_ : 0 < u) (_ : 10 ^ u < 2 ^ v)
      (_ : (10 * D + 11) * v ≤ 10 * B * u), True :=
  ⟨5, 0, 1, 4, by decide, by decide, by decide, trivial⟩

/-! ## Section 3: Pure-Kernel Conditional Non-Vacuity Receipts (`L ↔ ¬ D`, All 60 Conditional Theorems) -/

private lemma exists_cc_iff_not_conj :
    (∃ (x : ℕ) (_ : IsCarmichaelCounterexample x), True) ↔ ¬ CarmichaelConjecture := by
  constructor
  · rintro ⟨x, hx, _⟩ hc; exact hc x hx
  · intro hnc
    by_contra h
    exact hnc (fun x hx => h ⟨x, hx, trivial⟩)

private lemma exists_case1_iff_not_noCase1 :
    (∃ (x : ℕ) (_ : IsCarmichaelCounterexample x) (_ : ¬ 27 ∣ x), True) ↔
      ¬ NoCase1CarmichaelCounterexample := by
  constructor
  · rintro ⟨x, hx, h27, _⟩ h; exact h x ⟨hx, h27⟩
  · intro hnc
    by_contra h
    exact hnc (fun x ⟨hx, h27⟩ => h ⟨x, hx, h27, trivial⟩)

private lemma exists_case2_iff_not_noCase2 :
    (∃ (x : ℕ) (_ : IsCarmichaelCounterexample x) (_ : 27 ∣ x), True) ↔
      ¬ NoCase2CarmichaelCounterexample := by
  constructor
  · rintro ⟨x, hx, h27, _⟩ h; exact h x ⟨hx, h27⟩
  · intro hnc
    by_contra h
    exact hnc (fun x ⟨hx, h27⟩ => h ⟨x, hx, h27, trivial⟩)

private lemma exists_k10_iff_not_noK10 :
    (∃ (m : ℕ) (_ : IsDivisibleTotientWitness 10 m), True) ↔
      ¬ NoK10DivisibleTotientWitness := by
  constructor
  · rintro ⟨m, hm, _⟩ h; exact h m hm
  · intro hnc
    by_contra h
    exact hnc (fun m hm => h ⟨m, hm, trivial⟩)

-- 34 receipts conditional on `CarmichaelConjecture`

theorem four_dvd_counterexample_cond :
    (∃ (x : ℕ) (_ : IsCarmichaelCounterexample x), True) ↔ ¬ CarmichaelConjecture :=
  exists_cc_iff_not_conj

theorem nine_dvd_counterexample_cond :
    (∃ (x : ℕ) (_ : IsCarmichaelCounterexample x), True) ↔ ¬ CarmichaelConjecture :=
  exists_cc_iff_not_conj

theorem fortynine_dvd_counterexample_cond :
    (∃ (x : ℕ) (_ : IsCarmichaelCounterexample x), True) ↔ ¬ CarmichaelConjecture :=
  exists_cc_iff_not_conj

theorem fortythree_sq_dvd_counterexample_cond :
    (∃ (x : ℕ) (_ : IsCarmichaelCounterexample x), True) ↔ ¬ CarmichaelConjecture :=
  exists_cc_iff_not_conj

theorem carmichael_case_split_cond :
    (∃ (x : ℕ) (_ : IsCarmichaelCounterexample x), True) ↔ ¬ CarmichaelConjecture :=
  exists_cc_iff_not_conj

theorem carmichael_counterexample_ge_10_pow_37_cond :
    (∃ (x : ℕ) (_ : IsCarmichaelCounterexample x), True) ↔ ¬ CarmichaelConjecture :=
  exists_cc_iff_not_conj

theorem carmichael_counterexample_gt_10_pow_37_cond :
    (∃ (x : ℕ) (_ : IsCarmichaelCounterexample x), True) ↔ ¬ CarmichaelConjecture :=
  exists_cc_iff_not_conj

theorem carmichael_counterexample_gt_10_pow_400_cond :
    (∃ (x : ℕ) (_ : IsCarmichaelCounterexample x), True) ↔ ¬ CarmichaelConjecture :=
  exists_cc_iff_not_conj

theorem carmichael_counterexample_gt_10_pow_1000_cond :
    (∃ (x : ℕ) (_ : IsCarmichaelCounterexample x), True) ↔ ¬ CarmichaelConjecture :=
  exists_cc_iff_not_conj

theorem carmichael_counterexample_gt_10_pow_10000_cond :
    (∃ (x : ℕ) (_ : IsCarmichaelCounterexample x), True) ↔ ¬ CarmichaelConjecture :=
  exists_cc_iff_not_conj

theorem carmichael_counterexample_gt_10_pow_10117_cond :
    (∃ (x : ℕ) (_ : IsCarmichaelCounterexample x), True) ↔ ¬ CarmichaelConjecture :=
  exists_cc_iff_not_conj

theorem carmichael_counterexample_gt_10_pow_10119_cond :
    (∃ (x : ℕ) (_ : IsCarmichaelCounterexample x), True) ↔ ¬ CarmichaelConjecture :=
  exists_cc_iff_not_conj

theorem carmichael_totient_gt_10_pow_10117_cond :
    (∃ (x : ℕ) (_ : IsCarmichaelCounterexample x), True) ↔ ¬ CarmichaelConjecture :=
  exists_cc_iff_not_conj

theorem carmichael_totient_gt_10_pow_10118_cond :
    (∃ (x : ℕ) (_ : IsCarmichaelCounterexample x), True) ↔ ¬ CarmichaelConjecture :=
  exists_cc_iff_not_conj

theorem exists_reduced_counterexample_dvd_cond :
    (∃ (x : ℕ) (_ : IsCarmichaelCounterexample x), True) ↔ ¬ CarmichaelConjecture :=
  exists_cc_iff_not_conj

theorem klee_three_way_case_split_cond :
    (∃ (x : ℕ) (_ : IsCarmichaelCounterexample x), True) ↔ ¬ CarmichaelConjecture :=
  exists_cc_iff_not_conj

theorem exists_minimal_counterexample_cond :
    (∃ (_ : ∃ (x : ℕ), IsCarmichaelCounterexample x), True) ↔ ¬ CarmichaelConjecture := by
  constructor
  · rintro ⟨⟨x, hx⟩, _⟩ hc; exact hc x hx
  · intro hnc
    rcases exists_cc_iff_not_conj.2 hnc with ⟨x, hx, _⟩
    exact ⟨⟨x, hx⟩, trivial⟩

theorem isReduced_of_isMinimal_cond :
    (∃ (x : ℕ) (_ : IsMinimalCounterexample x), True) ↔ ¬ CarmichaelConjecture := by
  constructor
  · rintro ⟨x, hx, _⟩ hc; exact hc x hx.1
  · intro hnc
    rcases exists_cc_iff_not_conj.2 hnc with ⟨x, hx, _⟩
    rcases exists_minimal_of_exists_cc ⟨x, hx⟩ with ⟨x0, hx0⟩
    exact ⟨x0, hx0, trivial⟩

theorem minimal_counterexample_structure_cond :
    (∃ (x₀ : ℕ) (_ : IsMinimalCounterexample x₀), True) ↔ ¬ CarmichaelConjecture :=
  isReduced_of_isMinimal_cond

theorem not_eight_dvd_of_reduced_cond :
    (∃ (x : ℕ) (_ : IsReducedCounterexample x), True) ↔ ¬ CarmichaelConjecture := by
  constructor
  · rintro ⟨x, hx, _⟩ hc; exact hc x hx.1
  · intro hnc
    rcases isReduced_of_isMinimal_cond.2 hnc with ⟨x, hx, _⟩
    exact ⟨x, reduced_of_minimal hx, trivial⟩

theorem exact_four_dvd_of_reduced_cond :
    (∃ (x : ℕ) (_ : IsReducedCounterexample x), True) ↔ ¬ CarmichaelConjecture :=
  not_eight_dvd_of_reduced_cond

theorem fermat_primes_not_dvd_of_reduced_cond :
    (∃ (x : ℕ) (_ : IsReducedCounterexample x), True) ↔ ¬ CarmichaelConjecture :=
  not_eight_dvd_of_reduced_cond

theorem not_fermat_prime_dvd_of_reduced_cond :
    (∃ (x : ℕ) (m : ℕ) (_ : IsReducedCounterexample x) (_ : 2 ≤ m) (_ : Nat.Prime (2 ^ m + 1)), True) ↔
      ¬ CarmichaelConjecture := by
  constructor
  · rintro ⟨x, _, hx, _, _, _⟩ hc; exact hc x hx.1
  · intro hnc
    rcases not_eight_dvd_of_reduced_cond.2 hnc with ⟨x, hx, _⟩
    exact ⟨x, 2, hx, le_rfl, by decide, trivial⟩

theorem base_mul_prod_sq_dvd_cond :
    (∃ (x : ℕ) (_ : IsCarmichaelCounterexample x) (S : Finset ℕ)
      (_ : ∀ p ∈ S, Nat.Prime p ∧ 5 ≤ p ∧ p ^ 2 ∣ x), True) ↔ ¬ CarmichaelConjecture := by
  constructor
  · rintro ⟨x, hx, _, _, _⟩ hc; exact hc x hx
  · intro hnc
    rcases exists_cc_iff_not_conj.2 hnc with ⟨x, hx, _⟩
    exact ⟨x, hx, ∅, by simp, trivial⟩

theorem base_mul_prod_sq_dvd_case1_cond :
    (∃ (x : ℕ) (_ : IsCarmichaelCounterexample x) (S : Finset ℕ)
      (_ : ∀ p ∈ S, Nat.Prime p ∧ 5 ≤ p ∧ p ^ 2 ∣ x), True) ↔ ¬ CarmichaelConjecture :=
  base_mul_prod_sq_dvd_cond

theorem carmichael_bound_from_certificate_cond :
    (∃ (cert : CarmichaelBoundCertificate) (x : ℕ) (_ : IsCarmichaelCounterexample x), True) ↔
      ¬ CarmichaelConjecture := by
  constructor
  · rintro ⟨_, x, hx, _⟩ hc; exact hc x hx
  · intro hnc
    rcases exists_cc_iff_not_conj.2 hnc with ⟨x, hx, _⟩
    exact ⟨sampleBoundCert, x, hx, trivial⟩

theorem carmichael_bound_strict_from_certificate_cond :
    (∃ (cert : CarmichaelBoundCertificate) (_ : 0 < cert.digits) (x : ℕ)
      (_ : IsCarmichaelCounterexample x), True) ↔ ¬ CarmichaelConjecture := by
  constructor
  · rintro ⟨_, _, x, hx, _⟩ hc; exact hc x hx
  · intro hnc
    rcases exists_cc_iff_not_conj.2 hnc with ⟨x, hx, _⟩
    exact ⟨sampleBoundCert, by rw [sampleBoundCert_digits]; decide, x, hx, trivial⟩

theorem step_6k_plus_1_cond :
    (∃ (x : ℕ) (K : Finset ℕ) (_ : IsCarmichaelCounterexample x)
      (_ : ∀ p ∈ K, Nat.Prime p ∧ 5 ≤ p ∧ p ^ 2 ∣ x)
      (_ : Nat.Prime (6 * ∏ p ∈ K, p + 1)), True) ↔ ¬ CarmichaelConjecture := by
  constructor
  · rintro ⟨x, _, hx, _, _, _⟩ hc; exact hc x hx
  · intro hnc
    rcases exists_cc_iff_not_conj.2 hnc with ⟨x, hx, _⟩
    exact ⟨x, ∅, hx, by simp, by decide, trivial⟩

theorem prime_dvd_of_ford_7_2_cond :
    (∃ (x : ℕ) (d : ℕ) (e : ℕ) (_ : IsCarmichaelCounterexample x) (_ : d ∣ x)
      (_ : d.Coprime (x / d)) (_ : e ∣ x / d / rad (x / d))
      (_ : Nat.Prime (1 + e * d.totient)), True) ↔ ¬ CarmichaelConjecture := by
  constructor
  · rintro ⟨x, _, _, hx, _, _, _, _, _⟩ hc; exact hc x hx
  · intro hnc
    rcases exists_cc_iff_not_conj.2 hnc with ⟨x, hx, _⟩
    exact ⟨x, 1, 1, hx, one_dvd x, Nat.coprime_one_left _, one_dvd _, by decide, trivial⟩

theorem ford_lemma_7_2_cond :
    (∃ (x : ℕ) (d : ℕ) (e : ℕ) (_ : IsCarmichaelCounterexample x) (_ : d ∣ x)
      (_ : d.Coprime (x / d)) (_ : rad d.totient ∣ x) (_ : e ∣ x / d / rad (x / d))
      (_ : Nat.Prime (1 + e * d.totient)), True) ↔ ¬ CarmichaelConjecture := by
  constructor
  · rintro ⟨x, _, _, hx, _, _, _, _, _, _⟩ hc; exact hc x hx
  · intro hnc
    rcases exists_cc_iff_not_conj.2 hnc with ⟨x, hx, _⟩
    refine ⟨x, 1, 1, hx, one_dvd x, Nat.coprime_one_left _, ?_, one_dvd _, by decide, trivial⟩
    simp [rad]

theorem prime_sq_dvd_of_ford_7_2_cond :
    (∃ (x : ℕ) (d : ℕ) (e : ℕ) (_ : IsCarmichaelCounterexample x) (_ : d ∣ x)
      (_ : rad d.totient ∣ x) (_ : e ∣ x / d / rad (x / d))
      (_ : Nat.Prime (1 + e * d.totient)) (_ : 1 + e * d.totient ∣ x), True) ↔
      ¬ CarmichaelConjecture := by
  constructor
  · rintro ⟨x, _, _, hx, _, _, _, _, _, _⟩ hc; exact hc x hx
  · intro hnc
    rcases exists_cc_iff_not_conj.2 hnc with ⟨x, hx, _⟩
    have h2 : 2 ∣ x := dvd_trans ⟨2, rfl⟩ (four_dvd_of_cc hx)
    refine ⟨x, 1, 1, hx, one_dvd x, ?_, one_dvd _, by decide, ?_, trivial⟩
    · simp [rad]
    · simpa using h2

theorem prime_sq_dvd_of_pred_primes_dvd_cond :
    (∃ (x : ℕ) (P : ℕ) (_ : IsCarmichaelCounterexample x) (_ : Nat.Prime P)
      (_ : P ∣ x) (_ : ∀ (q : ℕ), Nat.Prime q → q ∣ P - 1 → q ∣ x), True) ↔
      ¬ CarmichaelConjecture := by
  constructor
  · rintro ⟨x, _, hx, _, _, _, _⟩ hc; exact hc x hx
  · intro hnc
    rcases exists_cc_iff_not_conj.2 hnc with ⟨x, hx, _⟩
    have h2 : 2 ∣ x := dvd_trans ⟨2, rfl⟩ (four_dvd_of_cc hx)
    refine ⟨x, 2, hx, Nat.prime_two, h2, fun q hq hd => ?_, trivial⟩
    exact absurd (Nat.dvd_one.1 hd) hq.ne_one

theorem ford_product_split_counterexample_cond :
    (∃ (x : ℕ) (d : ℕ) (e : ℕ) (S : Finset ℕ) (_ : IsCarmichaelCounterexample x)
      (_ : d ∣ x) (_ : d.Coprime (x / d)) (_ : e ∣ x / d / rad (x / d))
      (_ : S.Nonempty) (_ : ∀ P ∈ S, Nat.Prime P)
      (_ : ∏ P ∈ S, (P - 1) = e * d.totient), True) ↔ ¬ CarmichaelConjecture := by
  constructor
  · rintro ⟨x, _, _, _, hx, _, _, _, _, _, _, _⟩ hc; exact hc x hx
  · intro hnc
    rcases exists_cc_iff_not_conj.2 hnc with ⟨x, hx, _⟩
    refine ⟨x, 1, 1, {2}, hx, one_dvd x, Nat.coprime_one_left _, one_dvd _,
      ⟨2, by simp⟩, by simp [Nat.prime_two], by simp, trivial⟩

theorem erdos_mul_prime_counterexample_iff_cond :
    (∃ (x : ℕ) (P : ℕ) (_ : IsCarmichaelCounterexample x) (_ : Nat.Prime P)
      (_ : ¬ P ∣ x) (_ : ¬ P ∣ x.totient), True) ↔ ¬ CarmichaelConjecture := by
  constructor
  · rintro ⟨x, _, hx, _, _, _, _⟩ hc; exact hc x hx
  · intro hnc
    rcases exists_cc_iff_not_conj.2 hnc with ⟨x, hx, _⟩
    rcases Nat.exists_infinite_primes (x + x.totient + 1) with ⟨P, hPge, hP⟩
    have hxpos : 0 < x := hx.1
    have hphipos : 0 < x.totient := Nat.totient_pos.2 hxpos
    have hPx : ¬ P ∣ x := fun h => by have := Nat.le_of_dvd hxpos h; omega
    have hPphi : ¬ P ∣ x.totient := fun h => by have := Nat.le_of_dvd hphipos h; omega
    exact ⟨x, P, hx, hP, hPx, hPphi, trivial⟩

-- 8 receipts conditional on `NoCase1CarmichaelCounterexample`

theorem carmichael_case1_exact_dvd_cond :
    (∃ (x : ℕ) (_ : IsCarmichaelCounterexample x) (_ : ¬ 27 ∣ x), True) ↔
      ¬ NoCase1CarmichaelCounterexample := exists_case1_iff_not_noCase1

theorem carmichael_case1_ge_10_pow_37_cond :
    (∃ (x : ℕ) (_ : IsCarmichaelCounterexample x) (_ : ¬ 27 ∣ x), True) ↔
      ¬ NoCase1CarmichaelCounterexample := exists_case1_iff_not_noCase1

theorem carmichael_case1_gt_10_pow_10240_cond :
    (∃ (x : ℕ) (_ : IsCarmichaelCounterexample x) (_ : ¬ 27 ∣ x), True) ↔
      ¬ NoCase1CarmichaelCounterexample := exists_case1_iff_not_noCase1

theorem carmichael_case1_totient_gt_10_pow_10240_cond :
    (∃ (x : ℕ) (_ : IsCarmichaelCounterexample x) (_ : ¬ 27 ∣ x), True) ↔
      ¬ NoCase1CarmichaelCounterexample := exists_case1_iff_not_noCase1

theorem thirteen_sq_dvd_case1_cond :
    (∃ (x : ℕ) (_ : IsCarmichaelCounterexample x) (_ : ¬ 27 ∣ x), True) ↔
      ¬ NoCase1CarmichaelCounterexample := exists_case1_iff_not_noCase1

theorem case1_bound_from_certificate_cond :
    (∃ (cert : Case1Certificate) (x : ℕ) (_ : IsCarmichaelCounterexample x) (_ : ¬ 27 ∣ x), True) ↔
      ¬ NoCase1CarmichaelCounterexample := by
  constructor
  · rintro ⟨_, x, hx, h27, _⟩ h; exact h x ⟨hx, h27⟩
  · intro hnc
    rcases exists_case1_iff_not_noCase1.2 hnc with ⟨x, hx, h27, _⟩
    exact ⟨sampleCase1Cert, x, hx, h27, trivial⟩

theorem forcedCase1_sound_cond :
    (∃ (x : ℕ) (p : ℕ) (_ : IsCarmichaelCounterexample x) (_ : ¬ 27 ∣ x) (_ : ForcedCase1 p), True) ↔
      ¬ NoCase1CarmichaelCounterexample := by
  constructor
  · rintro ⟨x, _, hx, h27, _, _⟩ h; exact h x ⟨hx, h27⟩
  · intro hnc
    rcases exists_case1_iff_not_noCase1.2 hnc with ⟨x, hx, h27, _⟩
    exact ⟨x, 7, hx, h27, ForcedCase1_pos, trivial⟩

theorem step_case1_12k_plus_1_cond :
    (∃ (x : ℕ) (K : Finset ℕ) (_ : IsCarmichaelCounterexample x) (_ : ¬ 27 ∣ x)
      (_ : ∀ p ∈ K, Nat.Prime p ∧ 5 ≤ p ∧ p ^ 2 ∣ x)
      (_ : Nat.Prime (12 * ∏ p ∈ K, p + 1)), True) ↔ ¬ NoCase1CarmichaelCounterexample := by
  constructor
  · rintro ⟨x, _, hx, h27, _, _, _⟩ h; exact h x ⟨hx, h27⟩
  · intro hnc
    rcases exists_case1_iff_not_noCase1.2 hnc with ⟨x, hx, h27, _⟩
    exact ⟨x, ∅, hx, h27, by simp, by decide, trivial⟩

-- 9 receipts conditional on `NoCase2CarmichaelCounterexample`

theorem carmichael_case2_exact_dvd_cond :
    (∃ (x : ℕ) (_ : IsCarmichaelCounterexample x) (_ : 27 ∣ x), True) ↔
      ¬ NoCase2CarmichaelCounterexample := exists_case2_iff_not_noCase2

theorem carmichael_case2_ge_10_pow_41_cond :
    (∃ (x : ℕ) (_ : IsCarmichaelCounterexample x) (_ : 27 ∣ x), True) ↔
      ¬ NoCase2CarmichaelCounterexample := exists_case2_iff_not_noCase2

theorem carmichael_case2_gt_10_pow_10117_cond :
    (∃ (x : ℕ) (_ : IsCarmichaelCounterexample x) (_ : 27 ∣ x), True) ↔
      ¬ NoCase2CarmichaelCounterexample := exists_case2_iff_not_noCase2

theorem carmichael_case2_totient_gt_10_pow_10118_cond :
    (∃ (x : ℕ) (_ : IsCarmichaelCounterexample x) (_ : 27 ∣ x), True) ↔
      ¬ NoCase2CarmichaelCounterexample := exists_case2_iff_not_noCase2

theorem nineteen_sq_dvd_case2_cond :
    (∃ (x : ℕ) (_ : IsCarmichaelCounterexample x) (_ : 27 ∣ x), True) ↔
      ¬ NoCase2CarmichaelCounterexample := exists_case2_iff_not_noCase2

theorem base_mul_prod_sq_dvd_case2_cond :
    (∃ (x : ℕ) (_ : IsCarmichaelCounterexample x) (_ : 27 ∣ x) (S : Finset ℕ)
      (_ : ∀ p ∈ S, Nat.Prime p ∧ 5 ≤ p ∧ p ^ 2 ∣ x), True) ↔
      ¬ NoCase2CarmichaelCounterexample := by
  constructor
  · rintro ⟨x, hx, h27, _, _, _⟩ h; exact h x ⟨hx, h27⟩
  · intro hnc
    rcases exists_case2_iff_not_noCase2.2 hnc with ⟨x, hx, h27, _⟩
    exact ⟨x, hx, h27, ∅, by simp, trivial⟩

theorem case2_bound_from_certificate_cond :
    (∃ (cert : Case2Certificate) (x : ℕ) (_ : IsCarmichaelCounterexample x) (_ : 27 ∣ x), True) ↔
      ¬ NoCase2CarmichaelCounterexample := by
  constructor
  · rintro ⟨_, x, hx, h27, _⟩ h; exact h x ⟨hx, h27⟩
  · intro hnc
    rcases exists_case2_iff_not_noCase2.2 hnc with ⟨x, hx, h27, _⟩
    exact ⟨sampleCase2Cert, x, hx, h27, trivial⟩

theorem forcedCase2_sound_cond :
    (∃ (x : ℕ) (p : ℕ) (_ : IsCarmichaelCounterexample x) (_ : 27 ∣ x) (_ : ForcedCase2 p), True) ↔
      ¬ NoCase2CarmichaelCounterexample := by
  constructor
  · rintro ⟨x, _, hx, h27, _, _⟩ h; exact h x ⟨hx, h27⟩
  · intro hnc
    rcases exists_case2_iff_not_noCase2.2 hnc with ⟨x, hx, h27, _⟩
    exact ⟨x, 7, hx, h27, ForcedCase2_pos, trivial⟩

theorem step_case2_18k_plus_1_cond :
    (∃ (x : ℕ) (K : Finset ℕ) (_ : IsCarmichaelCounterexample x) (_ : 27 ∣ x)
      (_ : ∀ p ∈ K, Nat.Prime p ∧ 5 ≤ p ∧ p ^ 2 ∣ x)
      (_ : Nat.Prime (18 * ∏ p ∈ K, p + 1)), True) ↔ ¬ NoCase2CarmichaelCounterexample := by
  constructor
  · rintro ⟨x, _, hx, h27, _, _, _⟩ h; exact h x ⟨hx, h27⟩
  · intro hnc
    rcases exists_case2_iff_not_noCase2.2 hnc with ⟨x, hx, h27, _⟩
    exact ⟨x, ∅, hx, h27, by simp, by decide, trivial⟩

-- 1 receipt conditional on `NoCase2bCarmichaelCounterexample`

theorem step_case2b_54k_plus_1_cond :
    (∃ (x : ℕ) (K : Finset ℕ) (_ : IsCarmichaelCounterexample x) (_ : 81 ∣ x)
      (_ : ∀ p ∈ K, Nat.Prime p ∧ 5 ≤ p ∧ p ^ 2 ∣ x)
      (_ : Nat.Prime (54 * ∏ p ∈ K, p + 1)), True) ↔ ¬ NoCase2bCarmichaelCounterexample := by
  constructor
  · rintro ⟨x, _, hx, h81, _, _, _⟩ h; exact h x ⟨hx, h81⟩
  · intro hnc
    have hex : ∃ x : ℕ, IsCarmichaelCounterexample x ∧ 81 ∣ x := by
      by_contra h
      exact hnc (fun x hx => h ⟨x, hx⟩)
    rcases hex with ⟨x, hx, h81⟩
    have h49 : 7 ^ 2 ∣ x := by simpa using fortynine_dvd_of_cc hx
    have h379 : Nat.Prime (54 * ∏ p ∈ ({7} : Finset ℕ), p + 1) := by
      simp only [Finset.prod_singleton]
      change Nat.Prime 379
      refine ⟨by simp, fun a b hab => ?_⟩
      by_cases ha : a = 1
      · exact Or.inl (by simp [ha])
      by_cases hb : b = 1
      · exact Or.inr (by simp [hb])
      have ha2 : 2 ≤ a := by
        rcases Nat.eq_zero_or_pos a with rfl | hpos
        · simp at hab
        · omega
      have hb2 : 2 ≤ b := by
        rcases Nat.eq_zero_or_pos b with rfl | hpos
        · simp at hab
        · omega
      have hnodiv : ∀ d : ℕ, 2 ≤ d → d ≤ 19 → ¬ d ∣ 379 := by
        intro d hd2 hd19
        have hmem : d ∈ ([2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19] : List ℕ) := by
          simp; omega
        have hall : ∀ x ∈ ([2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19] : List ℕ), ¬ x ∣ 379 := by
          decide
        exact hall d hmem
      have hle : a ≤ 19 ∨ b ≤ 19 := by
        by_contra h
        have ha20 : 20 ≤ a := by omega
        have hb20 : 20 ≤ b := by omega
        have : 20 * 20 ≤ a * b := Nat.mul_le_mul ha20 hb20
        omega
      rcases hle with h | h
      · exact absurd ⟨b, hab⟩ (hnodiv a ha2 h)
      · exact absurd ⟨a, mul_comm b a ▸ hab⟩ (hnodiv b hb2 h)
    refine ⟨x, {7}, hx, h81, ?_, h379, trivial⟩
    intro p hp
    simp only [Finset.mem_singleton] at hp
    subst hp
    exact ⟨by decide, by decide, h49⟩

-- 1 receipt conditional on `NoPomeranceNumber`

theorem pomerance_sufficient_condition_cond :
    (∃ (x : ℕ) (_ : 0 < x)
      (_ : ∀ (p : ℕ), Nat.Prime p → p - 1 ∣ x.totient → p ^ 2 ∣ x), True) ↔
      ¬ NoPomeranceNumber := by
  constructor
  · rintro ⟨x, hx, hpom, _⟩ h; exact h x ⟨hx, hpom⟩
  · intro hnc
    by_contra h
    exact hnc (fun x ⟨hx, hpom⟩ => h ⟨x, hx, hpom, trivial⟩)

-- 1 receipt conditional on `PomeranceConjectureFails`

theorem pomerance_conjecture_excludes_pomerance_numbers_cond :
    (∃ (_ : ∀ (S : Finset ℕ), S.Nonempty → (∀ q ∈ S, Nat.Prime q) →
        ∃ (p : ℕ), Nat.Prime p ∧ p ∉ S ∧ p - 1 ∣ ∏ q ∈ S, q * (q - 1))
      (x : ℕ) (_ : 0 < x), True) ↔ ¬ PomeranceConjectureFails := by
  constructor
  · rintro ⟨hconj, _, _, _⟩ hf; exact hf hconj
  · intro hnf
    have hconj : ∀ (S : Finset ℕ), S.Nonempty → (∀ q ∈ S, Nat.Prime q) →
        ∃ (p : ℕ), Nat.Prime p ∧ p ∉ S ∧ p - 1 ∣ ∏ q ∈ S, q * (q - 1) := by
      by_contra h
      exact hnf h
    exact ⟨hconj, 1, by decide, trivial⟩

-- 1 receipt conditional on `ExistsK6DivisibleTotientWitness`

theorem no_k6_witness_implies_carmichael_cond :
    (∃ (_ : ¬ ∃ (m : ℕ), IsDivisibleTotientWitness 6 m) (x : ℕ), True) ↔
      ¬ ExistsK6DivisibleTotientWitness := by
  constructor
  · rintro ⟨hno, _, _⟩ hex; exact hno hex
  · intro hno; exact ⟨hno, 0, trivial⟩

-- 5 receipts conditional on `NoK10DivisibleTotientWitness`

theorem k10_witness_ge_32000_cond :
    (∃ (m : ℕ) (_ : IsDivisibleTotientWitness 10 m), True) ↔
      ¬ NoK10DivisibleTotientWitness := exists_k10_iff_not_noK10

theorem k10_divisible_totient_ge_10_pow_60_cond :
    (∃ (m : ℕ) (_ : IsDivisibleTotientWitness 10 m), True) ↔
      ¬ NoK10DivisibleTotientWitness := exists_k10_iff_not_noK10

theorem k10_lemma_A_cond :
    (∃ (m : ℕ) (x : ℕ) (_ : IsDivisibleTotientWitness 10 m) (_ : 0 < x)
      (_ : x.totient = m), True) ↔ ¬ NoK10DivisibleTotientWitness := by
  constructor
  · rintro ⟨m, _, hm, _, _, _⟩ h; exact h m hm
  · intro hnc
    rcases exists_k10_iff_not_noK10.2 hnc with ⟨m, hm, _⟩
    rcases hm.1 with ⟨x, hxpos, hxtot⟩
    exact ⟨m, x, hm, hxpos, hxtot, trivial⟩

theorem k10DescentTree_sound_cond :
    (∃ (st : List ValConstraint) (K : ℕ) (m : ℕ) (x : ℕ)
      (_ : IsDivisibleTotientWitness 10 m) (_ : 0 < x) (_ : x.totient = m)
      (_ : K10DescentTree st K) (_ : ∀ c ∈ st, c.holds x), True) ↔
      ¬ NoK10DivisibleTotientWitness := by
  constructor
  · rintro ⟨_, _, m, _, hm, _, _, _, _, _⟩ h; exact h m hm
  · intro hnc
    rcases exists_k10_iff_not_noK10.2 hnc with ⟨m, hm, _⟩
    rcases hm.1 with ⟨x, hxpos, hxtot⟩
    exact ⟨[], 0, m, x, hm, hxpos, hxtot, K10DescentTree_pos, by simp, trivial⟩

theorem k10_bound_from_rung_certificate_cond :
    (∃ (K : ℕ) (_ : K10RungCertificate K) (m : ℕ) (_ : IsDivisibleTotientWitness 10 m), True) ↔
      ¬ NoK10DivisibleTotientWitness := by
  constructor
  · rintro ⟨_, _, m, hm, _⟩ h; exact h m hm
  · intro hnc
    rcases exists_k10_iff_not_noK10.2 hnc with ⟨m, hm, _⟩
    exact ⟨0, k10RungCert0, m, hm, trivial⟩

end CarmichaelSanity
