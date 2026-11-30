/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.NumberTheory.PrimeCounting

/-! # Palomar Challenge: Carmichael's Totient Conjecture (134 Compared Theorems) -/

@[expose] public section

namespace CarmichaelChallenge

def IsCarmichaelCounterexample (x : ℕ) : Prop :=
  0 < x ∧ ∀ y : ℕ, Nat.totient y = Nat.totient x → y = x

def IsReducedCounterexample (x : ℕ) : Prop :=
  IsCarmichaelCounterexample x ∧ ∀ d : ℕ, d ∣ x → d < x → ¬ IsCarmichaelCounterexample d

def IsMinimalCounterexample (x : ℕ) : Prop :=
  IsCarmichaelCounterexample x ∧ ∀ y : ℕ, y < x → ¬ IsCarmichaelCounterexample y

def rad (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors, p

def IsDivisibleTotientWitness (k m : ℕ) : Prop :=
  (∃ x : ℕ, 0 < x ∧ Nat.totient x = m) ∧
    ∀ y : ℕ, 0 < y → Nat.totient y = m → k ∣ y

def IsTotientValue (n : ℕ) : Prop :=
  ∃ y : ℕ, 0 < y ∧ Nat.totient y = n

noncomputable def V (X : ℕ) : ℕ :=
  open Classical in ((Finset.Icc 1 X).filter (fun n => IsTotientValue n)).card

noncomputable def V1 (X : ℕ) : ℕ :=
  open Classical in ((Finset.Icc 1 X).filter
    (fun n => ∃ x : ℕ, IsCarmichaelCounterexample x ∧ Nat.totient x = n)).card

noncomputable def VDiv (X a : ℕ) : ℕ :=
  open Classical in ((Finset.Icc 1 X).filter
    (fun n => IsTotientValue n ∧ ∀ y : ℕ, 0 < y → Nat.totient y = n → a ^ 2 ∣ y)).card

def ExactPowDvd (p a x : ℕ) : Prop :=
  p ^ a ∣ x ∧ ¬ p ^ (a + 1) ∣ x

inductive ForcedCase1 : ℕ → Prop
  | step6 {K : Finset ℕ} : (∀ q ∈ K, ForcedCase1 q) → Nat.Prime (6 * (∏ q ∈ K, q) + 1) → ForcedCase1 (6 * (∏ q ∈ K, q) + 1)
  | step12 {K : Finset ℕ} : (∀ q ∈ K, ForcedCase1 q) → Nat.Prime (12 * (∏ q ∈ K, q) + 1) → ForcedCase1 (12 * (∏ q ∈ K, q) + 1)

inductive ForcedCase2 : ℕ → Prop
  | step6 {K : Finset ℕ} : (∀ q ∈ K, ForcedCase2 q) → Nat.Prime (6 * (∏ q ∈ K, q) + 1) → ForcedCase2 (6 * (∏ q ∈ K, q) + 1)
  | step18 {K : Finset ℕ} : (∀ q ∈ K, ForcedCase2 q) → Nat.Prime (18 * (∏ q ∈ K, q) + 1) → ForcedCase2 (18 * (∏ q ∈ K, q) + 1)

structure Case1Certificate where
  ι : Type
  decEq : DecidableEq ι
  chunks : Finset ι
  chunkPrimes : ι → Finset ℕ
  pairwiseDisjoint : Set.PairwiseDisjoint (chunks : Set ι) chunkPrimes
  allForced : ∀ c ∈ chunks, ∀ p ∈ chunkPrimes c, ForcedCase1 p
  b0 : ℕ
  hb0 : 2 ^ b0 ≤ 4 * 9
  bc : ι → ℕ
  hbc : ∀ c ∈ chunks, 2 ^ (bc c) ≤ (∏ p ∈ chunkPrimes c, p) ^ 2
  p10 : ℕ
  q10 : ℕ
  hq10 : 0 < q10
  hlog : 10 ^ p10 < 2 ^ q10


def Case1Certificate.digits (cert : Case1Certificate) : ℕ :=
  cert.p10 * (cert.b0 + ∑ c ∈ cert.chunks, cert.bc c) / cert.q10

structure Case2Certificate where
  ι : Type
  decEq : DecidableEq ι
  chunks : Finset ι
  chunkPrimes : ι → Finset ℕ
  pairwiseDisjoint : Set.PairwiseDisjoint (chunks : Set ι) chunkPrimes
  allForced : ∀ c ∈ chunks, ∀ p ∈ chunkPrimes c, ForcedCase2 p
  b0 : ℕ
  hb0 : 2 ^ b0 ≤ 4 * 27
  bc : ι → ℕ
  hbc : ∀ c ∈ chunks, 2 ^ (bc c) ≤ (∏ p ∈ chunkPrimes c, p) ^ 2
  p10 : ℕ
  q10 : ℕ
  hq10 : 0 < q10
  hlog : 10 ^ p10 < 2 ^ q10


def Case2Certificate.digits (cert : Case2Certificate) : ℕ :=
  cert.p10 * (cert.b0 + ∑ c ∈ cert.chunks, cert.bc c) / cert.q10

structure CarmichaelBoundCertificate where
  case1 : Case1Certificate
  case2 : Case2Certificate

def CarmichaelBoundCertificate.digits (cert : CarmichaelBoundCertificate) : ℕ :=
  min cert.case1.digits cert.case2.digits

structure ValConstraint where
  p : ℕ
  k : ℕ
  exact : Bool

def ValConstraint.holds (c : ValConstraint) (x : ℕ) : Prop :=
  Nat.Prime c.p ∧ (if c.exact then ExactPowDvd c.p c.k x else c.p ^ c.k ∣ x)

def isK10Root (K a b : ℕ) : Prop :=
  2 ≤ a ∧ 2 ≤ b ∧ 2 ^ (a + 1) * 5 ^ (b - 1) < 10 ^ K

inductive K10DescentTree : List ValConstraint → ℕ → Prop
  | closed (st : List ValConstraint) (K : ℕ) (P : Finset ℕ) (exp : ℕ → ℕ) :
      (∀ p ∈ P, 1 ≤ exp p ∧ ∃ exact, (⟨p, exp p, exact⟩ : ValConstraint) ∈ st) →
      10 ^ K ≤ (∏ p ∈ P, p ^ (exp p - 1) * (p - 1)) → K10DescentTree st K
  | forceFive (st : List ValConstraint) (K : ℕ) (D : Finset ℕ) (exp : ℕ → ℕ) (e t P : ℕ) :
      5 ∈ D → (∀ q ∈ D, 1 ≤ exp q ∧ (⟨q, exp q, true⟩ : ValConstraint) ∈ st) → (2 ∉ D ∨ t = 0) →
      (∀ m x : ℕ, IsDivisibleTotientWitness 10 m → 0 < x → Nat.totient x = m →
        (∀ c ∈ st, c.holds x) → let d := ∏ q ∈ D, q ^ exp q; e ∣ (x / d) / rad (x / d)) →
      Nat.Prime P → (P - 1) * 2 ^ t = e * Nat.totient (∏ q ∈ D, q ^ exp q) →
      K10DescentTree (⟨P, 1, false⟩ :: st) K → K10DescentTree st K
  | forceTwo (st : List ValConstraint) (K : ℕ) (D : Finset ℕ) (exp : ℕ → ℕ) (e t P : ℕ) :
      2 ∈ D → (∀ q ∈ D, 1 ≤ exp q ∧ (⟨q, exp q, true⟩ : ValConstraint) ∈ st) → (5 ∉ D ∨ t = 0) →
      (∀ m x : ℕ, IsDivisibleTotientWitness 10 m → 0 < x → Nat.totient x = m →
        (∀ c ∈ st, c.holds x) → let d := ∏ q ∈ D, q ^ exp q; e ∣ (x / d) / rad (x / d)) →
      Nat.Prime P → (P - 1) * 5 ^ t = e * Nat.totient (∏ q ∈ D, q ^ exp q) →
      K10DescentTree (⟨P, 1, false⟩ :: st) K → K10DescentTree st K
  | powerSplit (st : List ValConstraint) (K p k : ℕ) :
      (⟨p, k, false⟩ : ValConstraint) ∈ st →
      K10DescentTree (⟨p, k, true⟩ :: st) K → K10DescentTree (⟨p, k + 1, false⟩ :: st) K → K10DescentTree st K
  | lemmaCFive (st : List ValConstraint) (K : ℕ) (D : Finset ℕ) (exp : ℕ → ℕ) (e t : ℕ) (S : Finset ℕ) :
      5 ∈ D → (∀ q ∈ D, 1 ≤ exp q ∧ (⟨q, exp q, true⟩ : ValConstraint) ∈ st) → (2 ∉ D ∨ t = 0) →
      (∀ m x : ℕ, IsDivisibleTotientWitness 10 m → 0 < x → Nat.totient x = m →
        (∀ c ∈ st, c.holds x) → let d := ∏ q ∈ D, q ^ exp q; e ∣ (x / d) / rad (x / d)) →
      (∀ P ∈ S, Nat.Prime P ∧ P ≠ 5) → (∏ P ∈ S, (P - 1)) * 2 ^ t = e * Nat.totient (∏ q ∈ D, q ^ exp q) →
      (∀ P ∈ S, K10DescentTree (⟨P, 1, false⟩ :: st) K) → K10DescentTree st K
  | lemmaCTwo (st : List ValConstraint) (K : ℕ) (D : Finset ℕ) (exp : ℕ → ℕ) (e t : ℕ) (S : Finset ℕ) :
      2 ∈ D → (∀ q ∈ D, 1 ≤ exp q ∧ (⟨q, exp q, true⟩ : ValConstraint) ∈ st) → (5 ∉ D ∨ t = 0) →
      (∀ m x : ℕ, IsDivisibleTotientWitness 10 m → 0 < x → Nat.totient x = m →
        (∀ c ∈ st, c.holds x) → let d := ∏ q ∈ D, q ^ exp q; e ∣ (x / d) / rad (x / d)) →
      (∀ P ∈ S, Nat.Prime P ∧ P ≠ 2) → (∏ P ∈ S, (P - 1)) * 5 ^ t = e * Nat.totient (∏ q ∈ D, q ^ exp q) →
      (∀ P ∈ S, K10DescentTree (⟨P, 1, false⟩ :: st) K) → K10DescentTree st K

structure K10RungCertificate (K : ℕ) : Prop where
  trees : ∀ a b : ℕ, isK10Root K a b → K10DescentTree [⟨2, a, true⟩, ⟨5, b, true⟩] K

def ceilDiv (M p : ℕ) : ℕ :=
  (M + p - 1) / p

def listCeilSum (M : ℕ) (ps : List ℕ) : ℕ :=
  (ps.map (ceilDiv M)).sum

noncomputable def atanhPoly (N : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range N, (2 : ℝ) * x ^ (2 * k + 1) / (2 * k + 1 : ℝ)

theorem totient_even_of_ge_three {n : ℕ} (hn : 3 ≤ n) : Even (Nat.totient n) := by sorry
theorem totient_two_mul_odd {n : ℕ} (hn : Odd n) : Nat.totient (2 * n) = Nat.totient n := by sorry
theorem four_dvd_counterexample {x : ℕ} (hx : IsCarmichaelCounterexample x) : 4 ∣ x := by sorry
theorem rad_pos (n : ℕ) : 0 < rad n := by sorry
theorem dvd_rad_of_mem_primeFactors {n p : ℕ} (hp : p ∈ n.primeFactors) : p ∣ rad n := by sorry
theorem rad_dvd_self (w : ℕ) : rad w ∣ w := by sorry
theorem totient_mul_of_primes_dvd : ∀ m z : ℕ, (∀ p : ℕ, Nat.Prime p → p ∣ m → p ∣ z) → Nat.totient (z * m) = Nat.totient z * m := by sorry
theorem totient_div_of_dvd_div_rad {w e : ℕ} (hw : 0 < w) (he : e ∣ w / rad w) : e ∣ w ∧ (∀ p : ℕ, Nat.Prime p → p ∣ e → p ∣ w) ∧ Nat.totient (w / e) * e = Nat.totient w := by sorry
theorem prime_dvd_of_ford_7_2 {x d e : ℕ} (hx : IsCarmichaelCounterexample x) (hd : d ∣ x) (hcop : Nat.Coprime d (x / d)) (he : e ∣ (x / d) / rad (x / d)) (hP : Nat.Prime (1 + e * Nat.totient d)) : (1 + e * Nat.totient d) ∣ x := by sorry
theorem prime_sq_dvd_of_pred_primes_dvd {x P : ℕ} (hx : IsCarmichaelCounterexample x) (hP : Nat.Prime P) (hPdvd : P ∣ x) (hpred : ∀ q : ℕ, Nat.Prime q → q ∣ P - 1 → q ∣ x) : P ^ 2 ∣ x := by sorry
theorem prime_sq_dvd_of_ford_7_2 {x d e : ℕ} (hx : IsCarmichaelCounterexample x) (hd : d ∣ x) (hrad : rad (Nat.totient d) ∣ x) (he : e ∣ (x / d) / rad (x / d)) (hP : Nat.Prime (1 + e * Nat.totient d)) (hPdvd : (1 + e * Nat.totient d) ∣ x) : (1 + e * Nat.totient d) ^ 2 ∣ x := by sorry
theorem ford_lemma_7_2 {x d e : ℕ} (hx : IsCarmichaelCounterexample x) (hd : d ∣ x) (hcop : Nat.Coprime d (x / d)) (hrad : rad (Nat.totient d) ∣ x) (he : e ∣ (x / d) / rad (x / d)) (hP : Nat.Prime (1 + e * Nat.totient d)) : (1 + e * Nat.totient d) ^ 2 ∣ x := by sorry
theorem rad_one : rad 1 = 1 := by sorry
theorem rad_six : rad 6 = 6 := by sorry
theorem nine_dvd_counterexample {x : ℕ} (hx : IsCarmichaelCounterexample x) : 9 ∣ x := by sorry
theorem fortynine_dvd_counterexample {x : ℕ} (hx : IsCarmichaelCounterexample x) : 49 ∣ x := by sorry
theorem fortythree_sq_dvd_counterexample {x : ℕ} (hx : IsCarmichaelCounterexample x) : 43 ^ 2 ∣ x := by sorry
theorem d_one_chain_closed : (¬ Nat.Prime 1807 ∧ 1807 = 13 * 139) ∧ ∀ e : ℕ, e ∣ 2 * 3 * 7 * 43 → (Nat.Prime (1 + e) ↔ e ∈ ({1, 2, 6, 42} : Finset ℕ)) := by sorry
theorem step_6k_plus_1 {x : ℕ} {K : Finset ℕ} (hx : IsCarmichaelCounterexample x) (hK : ∀ p ∈ K, Nat.Prime p ∧ 5 ≤ p ∧ p ^ 2 ∣ x) (hP : Nat.Prime (6 * (∏ p ∈ K, p) + 1)) : (6 * (∏ p ∈ K, p) + 1) ^ 2 ∣ x := by sorry
theorem step_case1_12k_plus_1 {x : ℕ} {K : Finset ℕ} (hx : IsCarmichaelCounterexample x) (h27 : ¬ 27 ∣ x) (hK : ∀ p ∈ K, Nat.Prime p ∧ 5 ≤ p ∧ p ^ 2 ∣ x) (hP : Nat.Prime (12 * (∏ p ∈ K, p) + 1)) : (12 * (∏ p ∈ K, p) + 1) ^ 2 ∣ x := by sorry
theorem step_case2_18k_plus_1 {x : ℕ} {K : Finset ℕ} (hx : IsCarmichaelCounterexample x) (h27 : 27 ∣ x) (hK : ∀ p ∈ K, Nat.Prime p ∧ 5 ≤ p ∧ p ^ 2 ∣ x) (hP : Nat.Prime (18 * (∏ p ∈ K, p) + 1)) : (18 * (∏ p ∈ K, p) + 1) ^ 2 ∣ x := by sorry
theorem thirteen_sq_dvd_case1 {x : ℕ} (hx : IsCarmichaelCounterexample x) (h27 : ¬ 27 ∣ x) : 13 ^ 2 ∣ x := by sorry
theorem carmichael_case_split {x : ℕ} (hx : IsCarmichaelCounterexample x) : (9 ∣ x ∧ ¬ 27 ∣ x ∧ 13 ^ 2 ∣ x) ∨ 27 ∣ x := by sorry
theorem forcedCase1_sound {x p : ℕ} (hx : IsCarmichaelCounterexample x) (h27 : ¬ 27 ∣ x) (hp : ForcedCase1 p) : Nat.Prime p ∧ 5 ≤ p ∧ p ^ 2 ∣ x := by sorry
theorem forcedCase2_sound {x p : ℕ} (hx : IsCarmichaelCounterexample x) (h27 : 27 ∣ x) (hp : ForcedCase2 p) : Nat.Prime p ∧ 5 ≤ p ∧ p ^ 2 ∣ x := by sorry
theorem base_mul_prod_sq_dvd_case1 {x : ℕ} (hx : IsCarmichaelCounterexample x) (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p ∧ 5 ≤ p ∧ p ^ 2 ∣ x) : (4 * 9) * (∏ p ∈ S, p ^ 2) ∣ x := by sorry
theorem base_mul_prod_sq_dvd_case2 {x : ℕ} (hx : IsCarmichaelCounterexample x) (h27 : 27 ∣ x) (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p ∧ 5 ≤ p ∧ p ^ 2 ∣ x) : (4 * 27) * (∏ p ∈ S, p ^ 2) ∣ x := by sorry
theorem base_mul_prod_sq_dvd {x : ℕ} (hx : IsCarmichaelCounterexample x) (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p ∧ 5 ≤ p ∧ p ^ 2 ∣ x) : (4 * 9) * (∏ p ∈ S, p ^ 2) ∣ x ∧ (27 ∣ x → (4 * 27) * (∏ p ∈ S, p ^ 2) ∣ x) := by sorry
theorem digit_bound_of_bit_sum {ι : Type*} {x B b0 p10 q10 : ℕ} {chunks : Finset ι} {G bc : ι → ℕ} (hx : 0 < x) (hdvd : B * (∏ c ∈ chunks, (G c) ^ 2) ∣ x) (hb0 : 2 ^ b0 ≤ B) (hbc : ∀ c ∈ chunks, 2 ^ (bc c) ≤ (G c) ^ 2) (hq10 : 0 < q10) (hlog : 10 ^ p10 < 2 ^ q10) : 10 ^ (p10 * (b0 + ∑ c ∈ chunks, bc c) / q10) ≤ x := by sorry
theorem digit_bound_strict_of_bit_sum {ι : Type*} {x B b0 p10 q10 : ℕ} {chunks : Finset ι} {G bc : ι → ℕ} (hx : 0 < x) (hdvd : B * (∏ c ∈ chunks, (G c) ^ 2) ∣ x) (hb0 : 2 ^ b0 ≤ B) (hbc : ∀ c ∈ chunks, 2 ^ (bc c) ≤ (G c) ^ 2) (hq10 : 0 < q10) (hlog : 10 ^ p10 < 2 ^ q10) (hDpos : 0 < p10 * (b0 + ∑ c ∈ chunks, bc c) / q10) : 10 ^ (p10 * (b0 + ∑ c ∈ chunks, bc c) / q10) < x := by sorry
theorem prime_of_lucas_witnesses {p : ℕ} (hp : 2 ≤ p) (hw : ∀ q : ℕ, Nat.Prime q → q ∣ p - 1 → ∃ a : ℕ, a ^ (p - 1) % p = 1 ∧ a ^ ((p - 1) / q) % p ≠ 1) : Nat.Prime p := by sorry
theorem case1_bound_from_certificate (cert : Case1Certificate) {x : ℕ} (hx : IsCarmichaelCounterexample x) (h27 : ¬ 27 ∣ x) : 10 ^ cert.digits ≤ x := by sorry
theorem case2_bound_from_certificate (cert : Case2Certificate) {x : ℕ} (hx : IsCarmichaelCounterexample x) (h27 : 27 ∣ x) : 10 ^ cert.digits ≤ x := by sorry
theorem carmichael_bound_from_certificate (cert : CarmichaelBoundCertificate) {x : ℕ} (hx : IsCarmichaelCounterexample x) : 10 ^ cert.digits ≤ x := by sorry
theorem carmichael_bound_strict_from_certificate (cert : CarmichaelBoundCertificate) (hD : 0 < cert.digits) {x : ℕ} (hx : IsCarmichaelCounterexample x) : 10 ^ cert.digits < x := by sorry
theorem carmichael_case1_exact_dvd {x : ℕ} (hx : IsCarmichaelCounterexample x) (h27 : ¬ 27 ∣ x) : 39006985068987641549082746726712092964 ∣ x := by sorry
theorem carmichael_case1_ge_10_pow_37 {x : ℕ} (hx : IsCarmichaelCounterexample x) (h27 : ¬ 27 ∣ x) : 10 ^ 37 ≤ x := by sorry
theorem carmichael_case2_exact_dvd {x : ℕ} (hx : IsCarmichaelCounterexample x) (h27 : 27 ∣ x) : 282933326509039004376060391380922250272332 ∣ x := by sorry
theorem carmichael_case2_ge_10_pow_41 {x : ℕ} (hx : IsCarmichaelCounterexample x) (h27 : 27 ∣ x) : 10 ^ 41 ≤ x := by sorry
theorem carmichael_counterexample_ge_10_pow_37 {x : ℕ} (hx : IsCarmichaelCounterexample x) : 10 ^ 37 ≤ x := by sorry
theorem carmichael_counterexample_gt_10_pow_37 {x : ℕ} (hx : IsCarmichaelCounterexample x) : 10 ^ 37 < x := by sorry
theorem totient_factorization_eq {n p : ℕ} (hn : n ≠ 0) (hp : Nat.Prime p) : (Nat.totient n).factorization p = (n.factorization p - 1) + ∑ q ∈ n.primeFactors.erase p, (q - 1).factorization p := by sorry
theorem prime_dvd_totient_iff {n p : ℕ} (hn : n ≠ 0) (hp : Nat.Prime p) : p ∣ Nat.totient n ↔ p ^ 2 ∣ n ∨ ∃ q ∈ n.primeFactors, p ∣ q - 1 := by sorry
theorem pomerance_sufficient_condition {x : ℕ} (hx : 0 < x) (hpom : ∀ p : ℕ, Nat.Prime p → (p - 1) ∣ Nat.totient x → p ^ 2 ∣ x) : IsCarmichaelCounterexample x := by sorry
theorem pomerance_conjecture_excludes_pomerance_numbers (hconj : ∀ S : Finset ℕ, S.Nonempty → (∀ q ∈ S, Nat.Prime q) → ∃ p : ℕ, Nat.Prime p ∧ p ∉ S ∧ (p - 1) ∣ ∏ q ∈ S, q * (q - 1)) {x : ℕ} (hx : 0 < x) (hpom : ∀ p : ℕ, Nat.Prime p → (p - 1) ∣ Nat.totient x → p ^ 2 ∣ x) : False := by sorry
theorem isReduced_of_isMinimal {x : ℕ} (hx : IsMinimalCounterexample x) : IsReducedCounterexample x := by sorry
theorem exists_minimal_counterexample (h : ∃ x : ℕ, IsCarmichaelCounterexample x) : ∃ x₀ : ℕ, IsMinimalCounterexample x₀ := by sorry
theorem exists_reduced_counterexample_dvd : ∀ x : ℕ, IsCarmichaelCounterexample x → ∃ d : ℕ, d ∣ x ∧ IsReducedCounterexample d := by sorry
theorem not_eight_dvd_of_reduced {x : ℕ} (hx : IsReducedCounterexample x) : ¬ (8 ∣ x) := by sorry
theorem exact_four_dvd_of_reduced {x : ℕ} (hx : IsReducedCounterexample x) : 4 ∣ x ∧ ¬ (8 ∣ x) := by sorry
theorem not_fermat_prime_dvd_of_reduced {x m : ℕ} (hx : IsReducedCounterexample x) (hm : 2 ≤ m) (hF : Nat.Prime (2 ^ m + 1)) : ¬ ((2 ^ m + 1) ∣ x) := by sorry
theorem fermat_primes_not_dvd_of_reduced {x : ℕ} (hx : IsReducedCounterexample x) : ¬ (5 ∣ x) ∧ ¬ (17 ∣ x) ∧ ¬ (257 ∣ x) ∧ ¬ (65537 ∣ x) := by sorry
theorem minimal_counterexample_structure {x₀ : ℕ} (hx₀ : IsMinimalCounterexample x₀) : 4 ∣ x₀ ∧ ¬ (8 ∣ x₀) ∧ ¬ (5 ∣ x₀) ∧ ¬ (17 ∣ x₀) ∧ ¬ (257 ∣ x₀) ∧ ¬ (65537 ∣ x₀) := by sorry
theorem erdos_mul_prime_counterexample_iff {x P : ℕ} (hx : IsCarmichaelCounterexample x) (hP : Nat.Prime P) (hPx : ¬ P ∣ x) (hPtot : ¬ P ∣ Nat.totient x) : IsCarmichaelCounterexample (P * x) ↔ ∀ y : ℕ, Nat.totient y = (P - 1) * Nat.totient x → P ∣ y := by sorry
theorem erdos_1958_totient_fiber_eq {m k q y : ℕ} (hm : 0 < m) (hk : 0 < k) (hq : Nat.Prime q) (hq_gt : k * m + 1 < q) (hP : Nat.Prime (1 + k * q)) (hexcl : ∀ j : ℕ, j ∣ k * m → j ≠ k → ¬ Nat.Prime (1 + j * q)) : Nat.totient y = k * q * m ↔ ∃ z : ℕ, Nat.totient z = m ∧ y = (1 + k * q) * z := by sorry
theorem totient_eq_ten_iff (y : ℕ) : Nat.totient y = 10 ↔ y = 11 ∨ y = 22 := by sorry
theorem erdos_1958_counterexample_step {x k q : ℕ} (hx : IsCarmichaelCounterexample x) (hk : 0 < k) (hq : Nat.Prime q) (hq_gt : k * Nat.totient x + 1 < q) (hP : Nat.Prime (1 + k * q)) (hexcl : ∀ j : ℕ, j ∣ k * Nat.totient x → j ≠ k → ¬ Nat.Prime (1 + j * q)) : IsCarmichaelCounterexample ((1 + k * q) * x) ∧ x < (1 + k * q) * x ∧ ¬ ((1 + k * q) ^ 2 ∣ (1 + k * q) * x) := by sorry
theorem erdos_1958_infinitude_from_sieve (hsieve : ∀ m B : ℕ, 0 < m → ∃ k q : ℕ, 0 < k ∧ Nat.Prime q ∧ k * m + 1 < q ∧ B < 1 + k * q ∧ Nat.Prime (1 + k * q) ∧ ∀ j : ℕ, j ∣ k * m → j ≠ k → ¬ Nat.Prime (1 + j * q)) (hex : ∃ x : ℕ, IsCarmichaelCounterexample x) : Set.Infinite {x : ℕ | IsCarmichaelCounterexample x} := by sorry
theorem exactPowDvd_or_succ_pow_dvd {p a x : ℕ} (h : p ^ a ∣ x) : ExactPowDvd p a x ∨ p ^ (a + 1) ∣ x := by sorry
theorem exactPowDvd_factorization {p x : ℕ} (hp : Nat.Prime p) (hx : 0 < x) : ExactPowDvd p (x.factorization p) x := by sorry
theorem coprime_div_of_exactPowDvd {p a x : ℕ} (hp : Nat.Prime p) (h : ExactPowDvd p a x) : Nat.Coprime (p ^ a) (x / p ^ a) := by sorry
theorem unitary_of_exactPowDvd_finset {D : Finset ℕ} {exp : ℕ → ℕ} {x : ℕ} (hD : ∀ p ∈ D, Nat.Prime p ∧ ExactPowDvd p (exp p) x) : (∏ p ∈ D, p ^ exp p) ∣ x ∧ Nat.Coprime (∏ p ∈ D, p ^ exp p) (x / ∏ p ∈ D, p ^ exp p) := by sorry
theorem totient_prod_primes {S : Finset ℕ} (hS : ∀ P ∈ S, Nat.Prime P) : Nat.totient (∏ P ∈ S, P) = ∏ P ∈ S, (P - 1) := by sorry
theorem ford_product_split_counterexample {x d e : ℕ} {S : Finset ℕ} (hx : IsCarmichaelCounterexample x) (hd : d ∣ x) (hcop : Nat.Coprime d (x / d)) (he : e ∣ (x / d) / rad (x / d)) (hS_ne : S.Nonempty) (hS_prime : ∀ P ∈ S, Nat.Prime P) (hprod : (∏ P ∈ S, (P - 1)) = e * Nat.totient d) : ∃ P ∈ S, P ∣ x := by sorry
theorem nineteen_sq_dvd_case2 {x : ℕ} (hx : IsCarmichaelCounterexample x) (h27 : 27 ∣ x) : 19 ^ 2 ∣ x := by sorry
theorem step_case2b_54k_plus_1 {x : ℕ} {K : Finset ℕ} (hx : IsCarmichaelCounterexample x) (h81 : 81 ∣ x) (hK : ∀ p ∈ K, Nat.Prime p ∧ 5 ≤ p ∧ p ^ 2 ∣ x) (hP : Nat.Prime (54 * (∏ p ∈ K, p) + 1)) : (54 * (∏ p ∈ K, p) + 1) ^ 2 ∣ x := by sorry
theorem klee_three_way_case_split {x : ℕ} (hx : IsCarmichaelCounterexample x) : (ExactPowDvd 3 2 x ∧ 13 ^ 2 ∣ x) ∨ (ExactPowDvd 3 3 x ∧ 19 ^ 2 ∣ x) ∨ (81 ∣ x ∧ 19 ^ 2 ∣ x) := by sorry
theorem no_k6_witness_implies_carmichael (h6 : ¬ ∃ m : ℕ, IsDivisibleTotientWitness 6 m) : ∀ x : ℕ, ¬ IsCarmichaelCounterexample x := by sorry
theorem not_totient_odd_gt_one {n m : ℕ} (hm_odd : Odd m) (hm_gt : 1 < m) : Nat.totient n ≠ m := by sorry
theorem k11_witness_110 : IsDivisibleTotientWitness 11 110 := by sorry
theorem k9_witness_54 : IsDivisibleTotientWitness 9 54 := by sorry
theorem k3_witness_54 : IsDivisibleTotientWitness 3 54 := by sorry
theorem k10_witness_iff (m : ℕ) : IsDivisibleTotientWitness 10 m ↔ (∃ x : ℕ, 0 < x ∧ Nat.totient x = m) ∧ (∀ y : ℕ, 0 < y → Nat.totient y = m → 2 ∣ y ∧ 5 ∣ y) := by sorry
theorem k10_lemma_A {m x : ℕ} (hm : IsDivisibleTotientWitness 10 m) (hx_pos : 0 < x) (hx_tot : Nat.totient x = m) : 4 ∣ x ∧ 25 ∣ x ∧ 100 ∣ x ∧ 40 ∣ m := by sorry
theorem k10_lemma_C_five {m x d e t : ℕ} {S : Finset ℕ} (hm : IsDivisibleTotientWitness 10 m) (hx_pos : 0 < x) (hx_tot : Nat.totient x = m) (hd : d ∣ x) (hcop : Nat.Coprime d (x / d)) (h5d : 5 ∣ d) (he : e ∣ (x / d) / rad (x / d)) (hguard : ¬ (2 ∣ d) ∨ t = 0) (hS_prime : ∀ P ∈ S, Nat.Prime P ∧ P ≠ 5) (hprod : (∏ P ∈ S, (P - 1)) * 2 ^ t = e * Nat.totient d) : ∃ P ∈ S, P ∣ x := by sorry
theorem k10_lemma_C_two {m x d e t : ℕ} {S : Finset ℕ} (hm : IsDivisibleTotientWitness 10 m) (hx_pos : 0 < x) (hx_tot : Nat.totient x = m) (hd : d ∣ x) (hcop : Nat.Coprime d (x / d)) (h2d : 2 ∣ d) (he : e ∣ (x / d) / rad (x / d)) (hguard : ¬ (5 ∣ d) ∨ t = 0) (hS_prime : ∀ P ∈ S, Nat.Prime P ∧ P ≠ 2) (hprod : (∏ P ∈ S, (P - 1)) * 5 ^ t = e * Nat.totient d) : ∃ P ∈ S, P ∣ x := by sorry
theorem k10_lemma_B {m x d e t P : ℕ} (hm : IsDivisibleTotientWitness 10 m) (hx_pos : 0 < x) (hx_tot : Nat.totient x = m) (hd : d ∣ x) (hcop : Nat.Coprime d (x / d)) (h5d : 5 ∣ d) (he : e ∣ (x / d) / rad (x / d)) (hguard : ¬ (2 ∣ d) ∨ t = 0) (hP : Nat.Prime P) (hprod : (P - 1) * 2 ^ t = e * Nat.totient d) : P ∣ x := by sorry
theorem k10_lemma_B2 {m x d e t P : ℕ} (hm : IsDivisibleTotientWitness 10 m) (hx_pos : 0 < x) (hx_tot : Nat.totient x = m) (hd : d ∣ x) (hcop : Nat.Coprime d (x / d)) (h2d : 2 ∣ d) (he : e ∣ (x / d) / rad (x / d)) (hguard : ¬ (5 ∣ d) ∨ t = 0) (hP : Nat.Prime P) (hprod : (P - 1) * 5 ^ t = e * Nat.totient d) : P ∣ x := by sorry
theorem k10_round1_five_force {m x a b i t P : ℕ} (hm : IsDivisibleTotientWitness 10 m) (hx_pos : 0 < x) (hx_tot : Nat.totient x = m) (ha : 2 ^ a ∣ x) (hb : ExactPowDvd 5 b x) (hb_ge2 : 2 ≤ b) (hi : i + 1 ≤ a) (hP : Nat.Prime P) (hprod : (P - 1) * 2 ^ t = 2 ^ i * (4 * 5 ^ (b - 1))) : P ∣ x := by sorry
theorem k10_round1_two_force {m x a b j t P : ℕ} (hm : IsDivisibleTotientWitness 10 m) (hx_pos : 0 < x) (hx_tot : Nat.totient x = m) (ha : ExactPowDvd 2 a x) (ha_ge2 : 2 ≤ a) (hb : 5 ^ b ∣ x) (hj : j + 1 ≤ b) (hP : Nat.Prime P) (hprod : (P - 1) * 5 ^ t = 5 ^ j * 2 ^ (a - 1)) : P ∣ x := by sorry
theorem k10_witness_ge_32000 {m : ℕ} (hm : IsDivisibleTotientWitness 10 m) : 32000 ≤ m := by sorry
theorem k10_nonroot_closed {K a b x : ℕ} (hx_pos : 0 < x) (ha : 2 ≤ a) (hb : 2 ≤ b) (h2a : 2 ^ a ∣ x) (h5b : 5 ^ b ∣ x) (hnonroot : ¬ isK10Root K a b) : 10 ^ K ≤ Nat.totient x := by sorry
theorem k10DescentTree_sound {st : List ValConstraint} {K m x : ℕ} (hm : IsDivisibleTotientWitness 10 m) (hx_pos : 0 < x) (hx_tot : Nat.totient x = m) (htree : K10DescentTree st K) (hst : ∀ c ∈ st, c.holds x) : 10 ^ K ≤ m := by sorry
theorem k10_bound_from_rung_certificate {K : ℕ} (cert : K10RungCertificate K) {m : ℕ} (hm : IsDivisibleTotientWitness 10 m) : 10 ^ K ≤ m := by sorry
theorem k10RungCertificate_4 : K10RungCertificate 4 := by sorry
theorem carmichael_case1_gt_10_pow_10240 {x : ℕ} (hx : IsCarmichaelCounterexample x) (h27 : ¬ 27 ∣ x) : 10 ^ 10240 < x := by sorry
theorem carmichael_case2_gt_10_pow_10117 {x : ℕ} (hx : IsCarmichaelCounterexample x) (h27 : 27 ∣ x) : 10 ^ 10117 < x := by sorry
theorem carmichael_counterexample_gt_10_pow_10117 {x : ℕ} (hx : IsCarmichaelCounterexample x) : 10 ^ 10117 < x := by sorry
theorem carmichael_counterexample_gt_10_pow_10000 {x : ℕ} (hx : IsCarmichaelCounterexample x) : 10 ^ 10000 < x := by sorry
theorem carmichael_counterexample_gt_10_pow_1000 {x : ℕ} (hx : IsCarmichaelCounterexample x) : 10 ^ 1000 < x := by sorry
theorem carmichael_counterexample_gt_10_pow_400 {x : ℕ} (hx : IsCarmichaelCounterexample x) : 10 ^ 400 < x := by sorry
theorem one_sub_sum_le_prod_one_sub {α : Type*} [DecidableEq α] (S : Finset α) (u : α → ℝ) (hu0 : ∀ i ∈ S, 0 ≤ u i) (hu1 : ∀ i ∈ S, u i ≤ 1) : 1 - ∑ i ∈ S, u i ≤ ∏ i ∈ S, (1 - u i) := by sorry
theorem totient_forcedDivisor_eq_real {b : ℕ} {S : Finset ℕ} (hb : b = 36 ∨ b = 108) (hS : ∀ p ∈ S, Nat.Prime p ∧ 5 ≤ p) : (Nat.totient (b * ∏ p ∈ S, p ^ 2) : ℝ) = ((b * ∏ p ∈ S, p ^ 2 : ℕ) : ℝ) * (1 / 3 : ℝ) * ∏ p ∈ S, (1 - (1 : ℝ) / (p : ℝ)) := by sorry
theorem totient_value_gt_of_forced_primes {D b x : ℕ} {S : Finset ℕ} (hx : 0 < x) (hb : b = 36 ∨ b = 108) (hS : ∀ p ∈ S, Nat.Prime p ∧ 5 ≤ p) (hdvd : b * ∏ p ∈ S, p ^ 2 ∣ x) (hbig : 6 * 10 ^ D ≤ b * ∏ p ∈ S, p ^ 2) (hrec : ∑ p ∈ S, (1 : ℝ) / (p : ℝ) < 1 / 2) : 10 ^ D < Nat.totient x := by sorry
theorem totient_mul_of_prime_dvd {u z : ℕ} (hu : 0 < u) (_hz : 0 < z) (hdvd : ∀ p : ℕ, Nat.Prime p → p ∣ u → p ∣ z) : Nat.totient (u * z) = u * Nat.totient z := by sorry
theorem totient_pow_mul_eq {a t r : ℕ} (ha : 0 < a) (ht : 1 ≤ t) (hr : 0 < r) : Nat.totient (a ^ t * r) = a ^ (t - 1) * Nat.totient (a * r) := by sorry
theorem exists_max_pow_dvd {a y : ℕ} (ha : 2 ≤ a) (hy : 0 < y) (hsq : a ^ 2 ∣ y) : ∃ t r : ℕ, 2 ≤ t ∧ 0 < r ∧ ¬ (a ∣ r) ∧ y = a ^ t * r := by sorry
theorem ford_lemma_7_4_7_5 {X a : ℕ} (ha : 2 ≤ a) : VDiv X a ≤ V (X / a) := by sorry
theorem V_mono : Monotone V := by sorry
theorem primeCounting_le_V (X : ℕ) : Nat.primeCounting (X + 1) ≤ V X := by sorry
theorem V_pos {X : ℕ} (hX : 1 ≤ X) : 0 < V X := by sorry
theorem V1_le_two_mul_V_div {a₁ a₂ : ℕ} (ha₁ : 2 ≤ a₁) (ha₂ : 2 ≤ a₂) (hcov : ∀ x : ℕ, IsCarmichaelCounterexample x → a₁ ^ 2 ∣ x ∨ a₂ ^ 2 ∣ x) (X : ℕ) : V1 X ≤ 2 * V (X / min a₁ a₂) := by sorry
theorem frequently_V1_div_V_lt {a₁ a₂ : ℕ} (ha₁ : 2 ≤ a₁) (ha₂ : 2 ≤ a₂) (hcov : ∀ x : ℕ, IsCarmichaelCounterexample x → a₁ ^ 2 ∣ x ∨ a₂ ^ 2 ∣ x) {c : ℝ} (hc : (2 : ℝ) / (min a₁ a₂ : ℕ) < c) : ∃ᶠ X : ℕ in Filter.atTop, (V1 X : ℝ) / (V X : ℝ) < c := by sorry
theorem liminf_V1_div_V_le_two_div_min {a₁ a₂ : ℕ} (ha₁ : 2 ≤ a₁) (ha₂ : 2 ≤ a₂) (hcov : ∀ x : ℕ, IsCarmichaelCounterexample x → a₁ ^ 2 ∣ x ∨ a₂ ^ 2 ∣ x) : Filter.liminf (fun X : ℕ => ((V1 X : ℝ) / (V X : ℝ))) Filter.atTop ≤ (2 : ℝ) / (min a₁ a₂ : ℕ) := by sorry
theorem corollary_value_and_density_transfer {H : ℕ} {S₁ S₂ : Finset ℕ} (hS₁ : ∀ p ∈ S₁, ForcedCase1 p) (hS₂ : ∀ p ∈ S₂, ForcedCase2 p) (hbig₁ : 6 * 10 ^ (2 * H) < 36 * ∏ p ∈ S₁, p ^ 2) (hbig₂ : 12 * 10 ^ (2 * H) < 108 * ∏ p ∈ S₂, p ^ 2) (hrec₁ : ∑ p ∈ S₁, (1 : ℝ) / (p : ℝ) < 1 / 2) (hrec₂ : ∑ p ∈ S₂, (1 : ℝ) / (p : ℝ) < 1 / 2) : (∀ x : ℕ, IsCarmichaelCounterexample x → 10 ^ (2 * H) < Nat.totient x) ∧ Filter.liminf (fun X : ℕ => ((V1 X : ℝ) / (V X : ℝ))) Filter.atTop < 1 / (10 : ℝ) ^ H := by sorry
theorem carmichael_liminf_density_lt_10_pow_neg_5057 : Filter.liminf (fun X : ℕ => ((V1 X : ℝ) / (V X : ℝ))) Filter.atTop < 1 / (10 : ℝ) ^ 5057 := by sorry
theorem inv_le_ceilDiv_div {M p : ℕ} (hM : 0 < M) (hp : 0 < p) : (1 : ℝ) / (p : ℝ) ≤ ((ceilDiv M p : ℕ) : ℝ) / (M : ℝ) := by sorry
theorem sum_inv_le_ceilDiv_sum {S : Finset ℕ} {M : ℕ} (hM : 0 < M) (hS : ∀ p ∈ S, 0 < p) : ∑ p ∈ S, (1 : ℝ) / (p : ℝ) ≤ ((∑ p ∈ S, ceilDiv M p : ℕ) : ℝ) / (M : ℝ) := by sorry
theorem finset_ceilSum_eq_listCeilSum {M : ℕ} : ∀ {ps : List ℕ}, ps.Nodup → (∑ p ∈ ps.toFinset, ceilDiv M p) = listCeilSum M ps := by sorry
theorem sum_inv_toFinset_lt_of_listCeilSum {ps : List ℕ} {M C : ℕ} (hM : 0 < M) (hnd : ps.Nodup) (hpos : ∀ p ∈ ps, 0 < p) (hsum : listCeilSum M ps < C) : ∑ p ∈ ps.toFinset, (1 : ℝ) / (p : ℝ) < (C : ℝ) / (M : ℝ) := by sorry
theorem sum_inv_le_card_div_min {B : Finset ℕ} {L : ℕ} (hL : 0 < L) (hB : ∀ p ∈ B, L ≤ p) : ∑ p ∈ B, (1 : ℝ) / (p : ℝ) ≤ (B.card : ℝ) / (L : ℝ) := by sorry
theorem sum_powersetCard_prod_le_pow {α : Type*} [DecidableEq α] (T : Finset α) (u : α → ℝ) (hu : ∀ s ∈ T, 0 ≤ u s) : ∀ j : ℕ, ∑ K ∈ T.powersetCard j, ∏ s ∈ K, u s ≤ (∑ s ∈ T, u s) ^ j := by sorry
theorem sum_Icc_pow_le_div_one_sub {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) (r : ℕ) : ∑ j ∈ Finset.Icc 1 r, t ^ j ≤ t / (1 - t) := by sorry
theorem sum_inv_additional_primes_le {T A Cmult : Finset ℕ} {r : ℕ} (hT : ∀ s ∈ T, 0 < s) (hC : ∀ c ∈ Cmult, 0 < c) (hA : ∀ P ∈ A, ∃ c ∈ Cmult, ∃ K ∈ T.powerset, 1 ≤ K.card ∧ K.card ≤ r ∧ P = c * (∏ s ∈ K, s) + 1) (ht1 : ∑ s ∈ T, (1 : ℝ) / (s : ℝ) < 1) : ∑ P ∈ A, (1 : ℝ) / (P : ℝ) ≤ (∑ c ∈ Cmult, (1 : ℝ) / (c : ℝ)) * ((∑ s ∈ T, (1 : ℝ) / (s : ℝ)) / (1 - ∑ s ∈ T, (1 : ℝ) / (s : ℝ))) := by sorry
theorem reciprocal_sum_le_of_seed_decomposition {S T B_tail A Cmult : Finset ℕ} {L r : ℕ} {t_hi : ℝ} (hcov : S ⊆ T ∪ B_tail ∪ A) (hT : ∀ s ∈ T, 0 < s) (hL : 0 < L) (hB : ∀ p ∈ B_tail, L ≤ p) (hC : ∀ c ∈ Cmult, 0 < c) (hA : ∀ P ∈ A, ∃ c ∈ Cmult, ∃ K ∈ T.powerset, 1 ≤ K.card ∧ K.card ≤ r ∧ P = c * (∏ s ∈ K, s) + 1) (ht_le : ∑ s ∈ T, (1 : ℝ) / (s : ℝ) ≤ t_hi) (ht_hi_lt : t_hi < 1) : ∑ p ∈ S, (1 : ℝ) / (p : ℝ) ≤ t_hi + (B_tail.card : ℝ) / (L : ℝ) + (∑ c ∈ Cmult, (1 : ℝ) / (c : ℝ)) * (t_hi / (1 - t_hi)) := by sorry
theorem reciprocal_sum_lt_half_of_seed_batch {S T B_tail A Cmult : Finset ℕ} {r : ℕ} (hcov : S ⊆ T ∪ B_tail ∪ A) (hT : ∀ s ∈ T, 0 < s) (hB_min : ∀ p ∈ B_tail, 10 ^ 8 ≤ p) (hB_card : B_tail.card ≤ 10 ^ 6) (hC : Cmult = {6, 12} ∨ Cmult = {6, 18}) (hA : ∀ P ∈ A, ∃ c ∈ Cmult, ∃ K ∈ T.powerset, 1 ≤ K.card ∧ K.card ≤ r ∧ P = c * (∏ s ∈ K, s) + 1) (ht_le : ∑ s ∈ T, (1 : ℝ) / (s : ℝ) ≤ 1 / 3) : ∑ p ∈ S, (1 : ℝ) / (p : ℝ) < 1 / 2 := by sorry
theorem atanhPoly_le_log_ratio {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (N : ℕ) : atanhPoly N x ≤ Real.log ((1 + x) / (1 - x)) := by sorry
theorem log_ratio_le_atanhPoly_add {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (N : ℕ) : Real.log ((1 + x) / (1 - x)) ≤ atanhPoly N x + 2 * x ^ (2 * N + 1) / (((2 * N + 1 : ℕ) : ℝ) * (1 - x ^ 2)) := by sorry
theorem ten_pow_1936274_lt_two_pow_6432163 : 10 ^ 1936274 < 2 ^ 6432163 := by sorry
theorem six_mul_ten_pow_lt_two_pow_of_margin {B D u v : ℕ} (hu : 0 < u) (hlog : 10 ^ u < 2 ^ v) (hmargin : (6 * D + 5) * v ≤ 6 * B * u) : 6 * 10 ^ D < 2 ^ B := by sorry
theorem twelve_mul_ten_pow_lt_two_pow_of_margin {B D u v : ℕ} (hu : 0 < u) (hlog : 10 ^ u < 2 ^ v) (hmargin : (10 * D + 11) * v ≤ 10 * B * u) : 12 * 10 ^ D < 2 ^ B := by sorry
theorem case1_100b_bit_transfer : 6 * 10 ^ 100000160994 < 2 ^ 332193344302 := by sorry
theorem case2_100b_bit_transfer : 12 * 10 ^ 100000160994 < 2 ^ 332193676061 := by sorry
theorem hundred_billion_value_and_density_from_seed_batches {S₁ T₁ B₁ A₁ S₂ T₂ B₂ A₂ : Finset ℕ} (hS₁ : ∀ p ∈ S₁, ForcedCase1 p) (hS₂ : ∀ p ∈ S₂, ForcedCase2 p) (hbits₁ : 2 ^ 332193344302 ≤ 36 * ∏ p ∈ S₁, p ^ 2) (hbits₂ : 2 ^ 332193676061 ≤ 108 * ∏ p ∈ S₂, p ^ 2) (hcov₁ : S₁ ⊆ T₁ ∪ B₁ ∪ A₁) (hT₁ : ∀ s ∈ T₁, 0 < s) (ht₁ : ∑ s ∈ T₁, (1 : ℝ) / (s : ℝ) ≤ 1 / 3) (hB₁_min : ∀ p ∈ B₁, 10 ^ 8 ≤ p) (hB₁_card : B₁.card ≤ 10 ^ 6) (hA₁ : ∀ P ∈ A₁, ∃ c ∈ ({6, 12} : Finset ℕ), ∃ K ∈ T₁.powerset, 1 ≤ K.card ∧ K.card ≤ 4 ∧ P = c * (∏ s ∈ K, s) + 1) (hcov₂ : S₂ ⊆ T₂ ∪ B₂ ∪ A₂) (hT₂ : ∀ s ∈ T₂, 0 < s) (ht₂ : ∑ s ∈ T₂, (1 : ℝ) / (s : ℝ) ≤ 1 / 3) (hB₂_min : ∀ p ∈ B₂, 10 ^ 8 ≤ p) (hB₂_card : B₂.card ≤ 10 ^ 6) (hA₂ : ∀ P ∈ A₂, ∃ c ∈ ({6, 18} : Finset ℕ), ∃ K ∈ T₂.powerset, 1 ≤ K.card ∧ K.card ≤ 4 ∧ P = c * (∏ s ∈ K, s) + 1) : (∀ x : ℕ, IsCarmichaelCounterexample x → 10 ^ 100000160994 < x ∧ 10 ^ 100000160994 < Nat.totient x) ∧ Filter.liminf (fun X : ℕ => ((V1 X : ℝ) / (V X : ℝ))) Filter.atTop < 1 / (10 : ℝ) ^ 50000080497 := by sorry
theorem ten_pow_59_lt_two_pow_196 : 10 ^ 59 < 2 ^ 196 := by sorry
theorem carmichael_case1_totient_gt_10_pow_10240 {x : ℕ} (hx : IsCarmichaelCounterexample x) (h27 : ¬ 27 ∣ x) : 10 ^ 10240 < Nat.totient x := by sorry
theorem carmichael_case2_totient_gt_10_pow_10118 {x : ℕ} (hx : IsCarmichaelCounterexample x) (h27 : 27 ∣ x) : 10 ^ 10118 < Nat.totient x := by sorry
theorem carmichael_in_kernel_value_and_density_10118 : (∀ x : ℕ, IsCarmichaelCounterexample x → 10 ^ 10118 < Nat.totient x) ∧ Filter.liminf (fun X : ℕ => ((V1 X : ℝ) / (V X : ℝ))) Filter.atTop < 1 / (10 : ℝ) ^ 5059 := by sorry
theorem carmichael_totient_gt_10_pow_10118 {x : ℕ} (hx : IsCarmichaelCounterexample x) : 10 ^ 10118 < Nat.totient x := by sorry
theorem carmichael_totient_gt_10_pow_10117 {x : ℕ} (hx : IsCarmichaelCounterexample x) : 10 ^ 10117 < Nat.totient x := by sorry
theorem carmichael_liminf_density_lt_10_pow_neg_5059 : Filter.liminf (fun X : ℕ => ((V1 X : ℝ) / (V X : ℝ))) Filter.atTop < 1 / (10 : ℝ) ^ 5059 := by sorry
theorem carmichael_counterexample_gt_10_pow_10119 {x : ℕ} (hx : IsCarmichaelCounterexample x) : 10 ^ 10119 < x := by sorry
theorem k10RungCertificate_60 : K10RungCertificate 60 := by sorry
theorem k10_divisible_totient_ge_10_pow_60 {m : ℕ} (hm : IsDivisibleTotientWitness 10 m) : 10 ^ 60 ≤ m := by sorry

end CarmichaelChallenge
