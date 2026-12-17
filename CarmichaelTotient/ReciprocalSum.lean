/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.MeanValue
public import CarmichaelTotient.ValueAndDensityTransfer

import Mathlib.Tactic

/-!
# Section 3 Reciprocal-Sum Bounds, `10^1936274 < 2^6432163`, and Unconditional `φ(x) > 10^10,118`

Eliminates the remaining written-only Section 3 reciprocal-sum and bit-to-decimal transfer
estimates completely inside Lean 4's pure kernel (`0 sorry`, `0 native_decide`, zero `set_option`):

1. **Exact Integer Ceiling-Sum Bound (`sum_inv_le_ceilDiv_sum`):**
   For any `M > 0` and positive integers `S`, `∑ p ∈ S, (1 / p : ℝ) ≤ (∑ p ∈ S, ⌈M/p⌉) / M`.
2. **General Section 3.1 Seed + Tail + `r`-Factor Additional-Primes Reciprocal-Sum Theorem
   (`reciprocal_sum_lt_half_of_seed_batch`, `reciprocal_sum_le_of_seed_decomposition`):**
   If `S ⊆ T ∪ B_tail ∪ A` with positive seeds (`∀ s ∈ T, 0 < s`), `∑_{s ∈ T} 1/s ≤ 1/3`,
   `B_tail` having `≤ 10^6` primes all `≥ 10^8`, and every `P ∈ A` of the form
   `c * (∏ s ∈ K, s) + 1` with positive multipliers `c ∈ Cmult` (`∀ c ∈ Cmult, 0 < c`,
   `∑ 1/c ≤ 1/4`, covering Case I `{6, 12}` and Case II `{6, 18}`) and `K ⊆ T` of size
   `1 ≤ |K| ≤ r`, then `∑ p ∈ S, (1 / p : ℝ) < 1 / 2`.
3. **Pure-Kernel Rational `log₁₀(2)` Bound (`ten_pow_1936274_lt_two_pow_6432163`):**
   Proves `10 ^ 1936274 < 2 ^ 6432163` unconditionally in Lean 4 via elementary derivative bounds
   on `log ((1 + x) / (1 - x))`, plus exact bit-to-value transfer inequalities
   (`six_mul_ten_pow_lt_two_pow_of_margin`, `case1_100b_bit_transfer`, `case2_100b_bit_transfer`)
   and the complete zero-written-gap Section 3 transfer theorem
   `hundred_billion_value_and_density_from_seed_batches`.
4. **Unconditional Pure-Kernel In-Kernel Totient Value and Tightened Bounds:**
   Reuses the already-verified 161-prime ladders (`check_case1_10240`, `check_case2_10117`) without
   re-evaluating `2 ^ 7488` or Lucas tests, proving unconditionally inside Lean 4's pure kernel:
   - `carmichael_totient_gt_10_pow_10117` (`10 ^ 10117 < Nat.totient x`),
   - `carmichael_totient_gt_10_pow_10118` (`10 ^ 10118 < Nat.totient x`),
   - `carmichael_case1_totient_gt_10_pow_10240`,
   - `carmichael_counterexample_gt_10_pow_10119` (`10 ^ 10119 < x`),
   - `carmichael_liminf_density_lt_10_pow_neg_5059` (`liminf V₁(X)/V(X) < 1 / 10 ^ 5059`).
-/

@[expose] public section

namespace CarmichaelTotient

open Filter Finset

/-! ## Part 1: Exact Integer Ceiling-Sum Reciprocal Bound -/

/-- Integer ceiling division `⌈M / p⌉ = (M + p - 1) / p`. -/
def ceilDiv (M p : ℕ) : ℕ :=
  (M + p - 1) / p

/-- Computable sum of `⌈M / p⌉` over a list `ps`. -/
def listCeilSum (M : ℕ) (ps : List ℕ) : ℕ :=
  (ps.map (ceilDiv M)).sum

/-- For `M > 0` and `p > 0`, `1 / p ≤ ⌈M / p⌉ / M` in `ℝ`. -/
theorem inv_le_ceilDiv_div {M p : ℕ} (hM : 0 < M) (hp : 0 < p) :
    (1 : ℝ) / (p : ℝ) ≤ ((ceilDiv M p : ℕ) : ℝ) / (M : ℝ) := by
  have hnat : M ≤ ceilDiv M p * p := by
    unfold ceilDiv
    have hdm := Nat.div_add_mod (M + p - 1) p
    have hlt := Nat.mod_lt (M + p - 1) hp
    rw [mul_comm] at hdm
    omega
  have hreal : (M : ℝ) ≤ ((ceilDiv M p : ℕ) : ℝ) * (p : ℝ) := by exact_mod_cast hnat
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hppos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  rw [div_le_div_iff₀ hppos hMpos]
  linarith

/-- Finite reciprocal-sum upper bound via exact integer ceiling sums:
`∑ p ∈ S, 1 / p ≤ (∑ p ∈ S, ⌈M / p⌉) / M`. -/
theorem sum_inv_le_ceilDiv_sum {S : Finset ℕ} {M : ℕ}
    (hM : 0 < M) (hS : ∀ p ∈ S, 0 < p) :
    ∑ p ∈ S, (1 : ℝ) / (p : ℝ) ≤ ((∑ p ∈ S, ceilDiv M p : ℕ) : ℝ) / (M : ℝ) := by
  calc ∑ p ∈ S, (1 : ℝ) / (p : ℝ)
      ≤ ∑ p ∈ S, ((ceilDiv M p : ℕ) : ℝ) / (M : ℝ) :=
        Finset.sum_le_sum fun p hp => inv_le_ceilDiv_div hM (hS p hp)
    _ = (∑ p ∈ S, ((ceilDiv M p : ℕ) : ℝ)) / (M : ℝ) := (Finset.sum_div _ _ _).symm
    _ = ((∑ p ∈ S, ceilDiv M p : ℕ) : ℝ) / (M : ℝ) := by push_cast; rfl

/-- Equality between `Finset` ceiling sum on `ps.toFinset` and computable `listCeilSum`
for duplicate-free lists. -/
theorem finset_ceilSum_eq_listCeilSum {M : ℕ} :
    ∀ {ps : List ℕ}, ps.Nodup → (∑ p ∈ ps.toFinset, ceilDiv M p) = listCeilSum M ps
  | [], _ => by simp [listCeilSum]
  | p :: ps, hnd => by
    rcases List.nodup_cons.mp hnd with ⟨hp, hps⟩
    have hp' : p ∉ ps.toFinset := by simpa using hp
    rw [List.toFinset_cons, Finset.sum_insert hp', finset_ceilSum_eq_listCeilSum hps]
    simp [listCeilSum]

/-- Strict reciprocal-sum bound from a strict integer ceiling-sum bound on a duplicate-free list. -/
theorem sum_inv_toFinset_lt_of_listCeilSum {ps : List ℕ} {M C : ℕ}
    (hM : 0 < M) (hnd : ps.Nodup) (hpos : ∀ p ∈ ps, 0 < p)
    (hsum : listCeilSum M ps < C) :
    ∑ p ∈ ps.toFinset, (1 : ℝ) / (p : ℝ) < (C : ℝ) / (M : ℝ) := by
  have hle := sum_inv_le_ceilDiv_sum (S := ps.toFinset) hM
    (fun p hp => hpos p (List.mem_toFinset.mp hp))
  rw [finset_ceilSum_eq_listCeilSum hnd] at hle
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hlt : ((listCeilSum M ps : ℕ) : ℝ) / (M : ℝ) < (C : ℝ) / (M : ℝ) := by
    exact div_lt_div_of_pos_right (by exact_mod_cast hsum) hMpos
  exact lt_of_le_of_lt hle hlt

/-! ## Part 2: General Section 3.1 Seed, Tail, and `r`-Factor Reciprocal-Sum Bounds -/

/-- Tail bound: if every `p ∈ B` satisfies `L ≤ p` (`0 < L`), then
`∑ p ∈ B, (1 / p : ℝ) ≤ B.card / L`. -/
theorem sum_inv_le_card_div_min {B : Finset ℕ} {L : ℕ}
    (hL : 0 < L) (hB : ∀ p ∈ B, L ≤ p) :
    ∑ p ∈ B, (1 : ℝ) / (p : ℝ) ≤ (B.card : ℝ) / (L : ℝ) := by
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  calc ∑ p ∈ B, (1 : ℝ) / (p : ℝ)
      ≤ ∑ _p ∈ B, (1 : ℝ) / (L : ℝ) := by
        refine Finset.sum_le_sum fun p hp => ?_
        have hLp : (L : ℝ) ≤ (p : ℝ) := by exact_mod_cast hB p hp
        exact one_div_le_one_div_of_le hLpos hLp
    _ = (B.card : ℝ) * ((1 : ℝ) / (L : ℝ)) := by simp
    _ = (B.card : ℝ) / (L : ℝ) := by ring

/-- Elementary symmetric sum bound for nonnegative weights `u`:
`∑ K ∈ T.powersetCard j, ∏ s ∈ K, u s ≤ (∑ s ∈ T, u s) ^ j`. -/
theorem sum_powersetCard_prod_le_pow {α : Type*} [DecidableEq α]
    (T : Finset α) (u : α → ℝ) (hu : ∀ s ∈ T, 0 ≤ u s) :
    ∀ j : ℕ, ∑ K ∈ T.powersetCard j, ∏ s ∈ K, u s ≤ (∑ s ∈ T, u s) ^ j
  | 0 => by simp
  | j + 1 => by
    classical
    rcases T.eq_empty_or_nonempty with rfl | hTne
    · have hemp : (∅ : Finset α).powersetCard (j + 1) = ∅ := by
        ext K; simp only [Finset.mem_powersetCard, Finset.subset_empty, Finset.notMem_empty,
          iff_false, not_and]
        rintro rfl
        simp
      rw [hemp]; simp
    · have ih := sum_powersetCard_prod_le_pow T u hu j
      have hT_nonneg : 0 ≤ ∑ s ∈ T, u s := Finset.sum_nonneg hu
      let t₀ : α := hTne.choose
      let f : Finset α → α × Finset α := fun K =>
        if h : K.Nonempty then (h.choose, K.erase h.choose) else (t₀, ∅)
      have hmap : ∀ K ∈ T.powersetCard (j + 1), f K ∈ T ×ˢ T.powersetCard j := by
        intro K hK
        rcases Finset.mem_powersetCard.mp hK with ⟨hKT, hcard⟩
        have hne : K.Nonempty := Finset.card_pos.mp (by omega)
        simp only [f, hne, ↓reduceDIte, Finset.mem_product, Finset.mem_powersetCard]
        refine ⟨hKT hne.choose_spec, ?_, ?_⟩
        · exact Subset.trans (Finset.erase_subset _ _) hKT
        · rw [Finset.card_erase_of_mem hne.choose_spec, hcard]
          omega
      have hinj : Set.InjOn f (T.powersetCard (j + 1) : Set (Finset α)) := by
        intro K₁ hK₁ K₂ hK₂ heq
        simp only [Finset.mem_coe, Finset.mem_powersetCard] at hK₁ hK₂
        have hne₁ : K₁.Nonempty := Finset.card_pos.mp (by omega)
        have hne₂ : K₂.Nonempty := Finset.card_pos.mp (by omega)
        simp only [f, hne₁, hne₂, ↓reduceDIte, Prod.mk.injEq] at heq
        set s₁ := hne₁.choose
        set s₂ := hne₂.choose
        have h1 : insert s₁ (K₁.erase s₁) = K₁ := Finset.insert_erase hne₁.choose_spec
        have h2 : insert s₂ (K₂.erase s₂) = K₂ := Finset.insert_erase hne₂.choose_spec
        calc K₁ = insert s₁ (K₁.erase s₁) := h1.symm
          _ = insert s₂ (K₂.erase s₂) := by rw [heq.2, heq.1]
          _ = K₂ := h2
      have hterm : ∀ K ∈ T.powersetCard (j + 1),
          ∏ x ∈ K, u x = u (f K).1 * ∏ x ∈ (f K).2, u x := by
        intro K hK
        rcases Finset.mem_powersetCard.mp hK with ⟨_, hcard⟩
        have hne : K.Nonempty := Finset.card_pos.mp (by omega)
        simp only [f, hne, ↓reduceDIte]
        exact (Finset.mul_prod_erase K u hne.choose_spec).symm
      let g : α × Finset α → ℝ := fun p => u p.1 * ∏ x ∈ p.2, u x
      calc ∑ K ∈ T.powersetCard (j + 1), ∏ x ∈ K, u x
          = ∑ K ∈ T.powersetCard (j + 1), g (f K) :=
              Finset.sum_congr rfl fun K hK => hterm K hK
        _ = ∑ p ∈ (T.powersetCard (j + 1)).image f, g p :=
              (Finset.sum_image (f := g) (fun K₁ hK₁ K₂ hK₂ heq => hinj hK₁ hK₂ heq)).symm
        _ ≤ ∑ p ∈ T ×ˢ T.powersetCard j, g p := by
              refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
              · intro p hp
                rcases Finset.mem_image.mp hp with ⟨K, hK, rfl⟩
                exact hmap K hK
              · intro p hp _
                rw [Finset.mem_product] at hp
                exact mul_nonneg (hu p.1 hp.1)
                  (Finset.prod_nonneg fun x hx => hu x ((Finset.mem_powersetCard.mp hp.2).1 hx))
        _ = (∑ s ∈ T, u s) * (∑ J ∈ T.powersetCard j, ∏ x ∈ J, u x) := by
              rw [Finset.sum_product, Finset.sum_mul]
              refine Finset.sum_congr rfl fun s _ => ?_
              dsimp only [g]
              rw [← Finset.mul_sum]
        _ ≤ (∑ s ∈ T, u s) * (∑ s ∈ T, u s) ^ j :=
              mul_le_mul_of_nonneg_left ih hT_nonneg
        _ = (∑ s ∈ T, u s) ^ (j + 1) := (pow_succ' _ j).symm

/-- Finite geometric-series upper bound: for `0 ≤ t < 1` and any `r : ℕ`,
`∑ j ∈ Finset.Icc 1 r, t ^ j ≤ t / (1 - t)`. -/
theorem sum_Icc_pow_le_div_one_sub {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) (r : ℕ) :
    ∑ j ∈ Finset.Icc 1 r, t ^ j ≤ t / (1 - t) := by
  have h1t : 0 < 1 - t := sub_pos.mpr ht1
  rw [le_div_iff₀ h1t]
  have hident : ∀ n : ℕ, (∑ j ∈ Finset.Icc 1 n, t ^ j) * (1 - t) = t - t ^ (n + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : n + 1 ∉ Finset.Icc 1 n := by simp
      rw [hIcc, Finset.sum_insert hnot, add_mul, ih, pow_succ]
      ring
  rw [hident r]
  have : 0 ≤ t ^ (r + 1) := pow_nonneg ht0 (r + 1)
  linarith

/-- **Section 3.1 `r`-Factor Additional-Primes Reciprocal-Sum Bound:**
If every `P ∈ A` has the form `P = c * (∏ s ∈ K, s) + 1` with `c ∈ Cmult` and `K ⊆ T` of
cardinality `1 ≤ |K| ≤ r`, and `t = ∑ s ∈ T, (1 / s : ℝ) < 1`, then
`∑ P ∈ A, (1 / P : ℝ) ≤ (∑ c ∈ Cmult, 1 / c) * (t / (1 - t))`. -/
theorem sum_inv_additional_primes_le
    {T A Cmult : Finset ℕ} {r : ℕ}
    (hT : ∀ s ∈ T, 0 < s)
    (hC : ∀ c ∈ Cmult, 0 < c)
    (hA : ∀ P ∈ A, ∃ c ∈ Cmult, ∃ K ∈ T.powerset,
      1 ≤ K.card ∧ K.card ≤ r ∧ P = c * (∏ s ∈ K, s) + 1)
    (ht1 : ∑ s ∈ T, (1 : ℝ) / (s : ℝ) < 1) :
    ∑ P ∈ A, (1 : ℝ) / (P : ℝ) ≤
      (∑ c ∈ Cmult, (1 : ℝ) / (c : ℝ)) *
        ((∑ s ∈ T, (1 : ℝ) / (s : ℝ)) / (1 - ∑ s ∈ T, (1 : ℝ) / (s : ℝ))) := by
  classical
  set t : ℝ := ∑ s ∈ T, (1 : ℝ) / (s : ℝ)
  have ht0 : 0 ≤ t := Finset.sum_nonneg fun s _ => by positivity
  have hC0 : 0 ≤ ∑ c ∈ Cmult, (1 : ℝ) / (c : ℝ) :=
    Finset.sum_nonneg fun c _ => by positivity
  set Ks : Finset (Finset ℕ) := (Finset.Icc 1 r).biUnion (fun j => T.powersetCard j)
  let f : ℕ → ℕ × Finset ℕ := fun P =>
    if h : P ∈ A then
      let c := (hA P h).choose
      let K := (hA P h).choose_spec.2.choose
      (c, K)
    else (0, ∅)
  have hf_map : ∀ P ∈ A, f P ∈ Cmult ×ˢ Ks := by
    intro P hP
    simp only [f, hP, ↓reduceDIte, Finset.mem_product]
    have hc := (hA P hP).choose_spec.1
    have hKspec := (hA P hP).choose_spec.2.choose_spec
    refine ⟨hc, Finset.mem_biUnion.mpr ⟨(hA P hP).choose_spec.2.choose.card, ?_, ?_⟩⟩
    · exact Finset.mem_Icc.mpr ⟨hKspec.2.1, hKspec.2.2.1⟩
    · exact Finset.mem_powersetCard.mpr ⟨Finset.mem_powerset.mp hKspec.1, rfl⟩
  have hf_inj : Set.InjOn f (A : Set ℕ) := by
    intro P₁ hP₁ P₂ hP₂ heq
    simp only [Finset.mem_coe] at hP₁ hP₂
    simp only [f, hP₁, hP₂, ↓reduceDIte, Prod.mk.injEq] at heq
    set c₁ := (hA P₁ hP₁).choose
    set K₁ := (hA P₁ hP₁).choose_spec.2.choose
    set c₂ := (hA P₂ hP₂).choose
    set K₂ := (hA P₂ hP₂).choose_spec.2.choose
    have hEq₁ : P₁ = c₁ * (∏ s ∈ K₁, s) + 1 := (hA P₁ hP₁).choose_spec.2.choose_spec.2.2.2
    have hEq₂ : P₂ = c₂ * (∏ s ∈ K₂, s) + 1 := (hA P₂ hP₂).choose_spec.2.choose_spec.2.2.2
    have hc : c₁ = c₂ := heq.1
    have hK : K₁ = K₂ := heq.2
    rw [hEq₁, hEq₂, hc, hK]
  have hf_le : ∀ P ∈ A,
      (1 : ℝ) / (P : ℝ) ≤ (1 : ℝ) / ((f P).1 : ℝ) * ∏ s ∈ (f P).2, (1 : ℝ) / (s : ℝ) := by
    intro P hP
    simp only [f, hP, ↓reduceDIte]
    set c := (hA P hP).choose
    set K := (hA P hP).choose_spec.2.choose
    have hc : c ∈ Cmult := (hA P hP).choose_spec.1
    have hKspec := (hA P hP).choose_spec.2.choose_spec
    have hKT : K ⊆ T := Finset.mem_powerset.mp hKspec.1
    have hPe : P = c * (∏ s ∈ K, s) + 1 := hKspec.2.2.2
    have hprod_pos : 0 < c * ∏ s ∈ K, s :=
      mul_pos (hC c hc) (Finset.prod_pos fun s hs => hT s (hKT hs))
    have hle_nat : c * ∏ s ∈ K, s ≤ P := by omega
    have hle_real : ((c * ∏ s ∈ K, s : ℕ) : ℝ) ≤ (P : ℝ) := by exact_mod_cast hle_nat
    have hpos_real : (0 : ℝ) < ((c * ∏ s ∈ K, s : ℕ) : ℝ) := Nat.cast_pos.mpr hprod_pos
    have hdiv := one_div_le_one_div_of_le hpos_real hle_real
    have hrhs : (1 : ℝ) / ((c * ∏ s ∈ K, s : ℕ) : ℝ) =
        (1 : ℝ) / (c : ℝ) * ∏ s ∈ K, (1 : ℝ) / (s : ℝ) := by
      push_cast
      rw [Finset.prod_div_distrib, Finset.prod_const_one, div_mul_div_comm, one_mul]
    rwa [← hrhs]
  let g : ℕ × Finset ℕ → ℝ := fun p => (1 : ℝ) / (p.1 : ℝ) * ∏ s ∈ p.2, (1 : ℝ) / (s : ℝ)
  have hsum_A : ∑ P ∈ A, (1 : ℝ) / (P : ℝ) ≤ ∑ p ∈ Cmult ×ˢ Ks, g p := by
    calc ∑ P ∈ A, (1 : ℝ) / (P : ℝ)
        ≤ ∑ P ∈ A, g (f P) := Finset.sum_le_sum fun P hP => hf_le P hP
      _ = ∑ p ∈ A.image f, g p :=
            (Finset.sum_image (f := g) (fun P₁ hP₁ P₂ hP₂ heq => hf_inj hP₁ hP₂ heq)).symm
      _ ≤ ∑ p ∈ Cmult ×ˢ Ks, g p := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
            · intro p hp
              rcases Finset.mem_image.mp hp with ⟨P, hP, rfl⟩
              exact hf_map P hP
            · intro p _ _
              exact mul_nonneg (by positivity) (Finset.prod_nonneg fun s _ => by positivity)
  have hprod_split :
      (∑ p ∈ Cmult ×ˢ Ks, g p) =
        (∑ c ∈ Cmult, (1 : ℝ) / (c : ℝ)) *
          (∑ K ∈ Ks, ∏ s ∈ K, (1 : ℝ) / (s : ℝ)) := by
    rw [Finset.sum_product, Finset.sum_mul]
    refine Finset.sum_congr rfl fun c _ => ?_
    dsimp only [g]
    rw [← Finset.mul_sum]
  have hdisj : Set.PairwiseDisjoint (Finset.Icc 1 r : Set ℕ) (fun j => T.powersetCard j) := by
    intro j₁ _ j₂ _ hne
    show Disjoint (T.powersetCard j₁) (T.powersetCard j₂)
    rw [Finset.disjoint_left]
    intro K h1 h2
    have c1 := (Finset.mem_powersetCard.mp h1).2
    have c2 := (Finset.mem_powersetCard.mp h2).2
    exact hne (c1.symm.trans c2)
  have hKs_le : ∑ K ∈ Ks, ∏ s ∈ K, (1 : ℝ) / (s : ℝ) ≤ t / (1 - t) := by
    rw [Finset.sum_biUnion hdisj]
    calc ∑ j ∈ Finset.Icc 1 r, ∑ K ∈ T.powersetCard j, ∏ s ∈ K, (1 : ℝ) / (s : ℝ)
        ≤ ∑ j ∈ Finset.Icc 1 r, t ^ j :=
          Finset.sum_le_sum fun j _ =>
            sum_powersetCard_prod_le_pow T (fun s => (1 : ℝ) / (s : ℝ))
              (fun s _ => by positivity) j
      _ ≤ t / (1 - t) := sum_Icc_pow_le_div_one_sub ht0 ht1 r
  calc ∑ P ∈ A, (1 : ℝ) / (P : ℝ)
      ≤ (∑ c ∈ Cmult, (1 : ℝ) / (c : ℝ)) * (∑ K ∈ Ks, ∏ s ∈ K, (1 : ℝ) / (s : ℝ)) := by
          rwa [← hprod_split]
    _ ≤ (∑ c ∈ Cmult, (1 : ℝ) / (c : ℝ)) * (t / (1 - t)) :=
          mul_le_mul_of_nonneg_left hKs_le hC0

/-- Helper: finite sum over a union of nonnegative terms is bounded by the sum of sums. -/
private theorem sum_union_le_of_nonneg {α : Type*} [DecidableEq α]
    (s₁ s₂ : Finset α) (f : α → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s₁ ∪ s₂, f x ≤ ∑ x ∈ s₁, f x + ∑ x ∈ s₂, f x := by
  have h := Finset.sum_union_inter (s₁ := s₁) (s₂ := s₂) (f := f)
  have hinter : 0 ≤ ∑ x ∈ s₁ ∩ s₂, f x := Finset.sum_nonneg fun x _ => hf x
  linarith

/-- **General Section 3.1 Seed-Decomposition Reciprocal-Sum Bound:**
If `S ⊆ T ∪ B_tail ∪ A`, with positive seeds (`∀ s ∈ T, 0 < s`), `t = ∑_{s ∈ T} 1/s ≤ t_hi < 1`,
every `p ∈ B_tail` at least `L > 0`, positive multipliers (`∀ c ∈ Cmult, 0 < c`), and every
`P ∈ A` of the form `c * ∏_{s ∈ K} s + 1` (`c ∈ Cmult`, `K ⊆ T`, `1 ≤ |K| ≤ r`), then
`∑ p ∈ S, (1 / p : ℝ) ≤ t_hi + B_tail.card / L + (∑ c ∈ Cmult, 1 / c) * (t_hi / (1 - t_hi))`. -/
theorem reciprocal_sum_le_of_seed_decomposition
    {S T B_tail A Cmult : Finset ℕ} {L r : ℕ} {t_hi : ℝ}
    (hcov : S ⊆ T ∪ B_tail ∪ A)
    (hT : ∀ s ∈ T, 0 < s)
    (hL : 0 < L) (hB : ∀ p ∈ B_tail, L ≤ p)
    (hC : ∀ c ∈ Cmult, 0 < c)
    (hA : ∀ P ∈ A, ∃ c ∈ Cmult, ∃ K ∈ T.powerset,
      1 ≤ K.card ∧ K.card ≤ r ∧ P = c * (∏ s ∈ K, s) + 1)
    (ht_le : ∑ s ∈ T, (1 : ℝ) / (s : ℝ) ≤ t_hi)
    (ht_hi_lt : t_hi < 1) :
    ∑ p ∈ S, (1 : ℝ) / (p : ℝ) ≤
      t_hi + (B_tail.card : ℝ) / (L : ℝ) +
        (∑ c ∈ Cmult, (1 : ℝ) / (c : ℝ)) * (t_hi / (1 - t_hi)) := by
  set t : ℝ := ∑ s ∈ T, (1 : ℝ) / (s : ℝ)
  have ht0 : 0 ≤ t := Finset.sum_nonneg fun s _ => by positivity
  have ht1 : t < 1 := lt_of_le_of_lt ht_le ht_hi_lt
  have hS_le : ∑ p ∈ S, (1 : ℝ) / (p : ℝ) ≤
      ∑ p ∈ T, (1 : ℝ) / (p : ℝ) + ∑ p ∈ B_tail, (1 : ℝ) / (p : ℝ) +
        ∑ p ∈ A, (1 : ℝ) / (p : ℝ) := by
    have h1 : ∑ p ∈ S, (1 : ℝ) / (p : ℝ) ≤ ∑ p ∈ T ∪ B_tail ∪ A, (1 : ℝ) / (p : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hcov fun _ _ _ => by positivity
    have h2 := sum_union_le_of_nonneg (T ∪ B_tail) A (fun p => (1 : ℝ) / (p : ℝ))
      (fun _ => by positivity)
    have h3 := sum_union_le_of_nonneg T B_tail (fun p => (1 : ℝ) / (p : ℝ))
      (fun _ => by positivity)
    linarith
  have hB_le : ∑ p ∈ B_tail, (1 : ℝ) / (p : ℝ) ≤ (B_tail.card : ℝ) / (L : ℝ) :=
    sum_inv_le_card_div_min hL hB
  have hA_le : ∑ p ∈ A, (1 : ℝ) / (p : ℝ) ≤
      (∑ c ∈ Cmult, (1 : ℝ) / (c : ℝ)) * (t / (1 - t)) :=
    sum_inv_additional_primes_le hT hC hA ht1
  have hmono : t / (1 - t) ≤ t_hi / (1 - t_hi) := by
    have h1 : 0 < 1 - t := sub_pos.mpr ht1
    have h2 : 0 < 1 - t_hi := sub_pos.mpr ht_hi_lt
    rw [div_le_div_iff₀ h1 h2]
    nlinarith
  have hC0 : 0 ≤ ∑ c ∈ Cmult, (1 : ℝ) / (c : ℝ) :=
    Finset.sum_nonneg fun c _ => by positivity
  have hA_hi : (∑ c ∈ Cmult, (1 : ℝ) / (c : ℝ)) * (t / (1 - t)) ≤
      (∑ c ∈ Cmult, (1 : ℝ) / (c : ℝ)) * (t_hi / (1 - t_hi)) :=
    mul_le_mul_of_nonneg_left hmono hC0
  linarith

/-- **Section 3.1 Paper-Specific Reciprocal-Sum Bound (`∑_{p ∈ S} 1/p < 1/2`):**
Directly formalizes the exact Draft 4 Section 3.1 estimate: with positive seeds (`∀ s ∈ T, 0 < s`),
`t ≤ 1/3`, `|B_tail| ≤ 10^6`, `∀ p ∈ B_tail, 10^8 ≤ p`, and `A` formed from `1..r` seeds with
multipliers `{6, 12}` (Case I) or `{6, 18}` (Case II), `∑ p ∈ S, (1 / p : ℝ) < 1 / 2`. -/
theorem reciprocal_sum_lt_half_of_seed_batch
    {S T B_tail A Cmult : Finset ℕ} {r : ℕ}
    (hcov : S ⊆ T ∪ B_tail ∪ A)
    (hT : ∀ s ∈ T, 0 < s)
    (hB_min : ∀ p ∈ B_tail, 10 ^ 8 ≤ p)
    (hB_card : B_tail.card ≤ 10 ^ 6)
    (hC : Cmult = {6, 12} ∨ Cmult = {6, 18})
    (hA : ∀ P ∈ A, ∃ c ∈ Cmult, ∃ K ∈ T.powerset,
      1 ≤ K.card ∧ K.card ≤ r ∧ P = c * (∏ s ∈ K, s) + 1)
    (ht_le : ∑ s ∈ T, (1 : ℝ) / (s : ℝ) ≤ 1 / 3) :
    ∑ p ∈ S, (1 : ℝ) / (p : ℝ) < 1 / 2 := by
  have hC_pos : ∀ c ∈ Cmult, 0 < c := by
    intro c hc
    rcases hC with rfl | rfl <;>
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc <;>
      rcases hc with rfl | rfl <;> norm_num
  have hC_sum : ∑ c ∈ Cmult, (1 : ℝ) / (c : ℝ) ≤ 1 / 4 := by
    rcases hC with rfl | rfl
    · rw [Finset.sum_pair (by decide : (6 : ℕ) ≠ 12)]; norm_num
    · rw [Finset.sum_pair (by decide : (6 : ℕ) ≠ 18)]; norm_num
  have hmain := reciprocal_sum_le_of_seed_decomposition
    (L := 10 ^ 8) (t_hi := 1 / 3) hcov hT (by norm_num) hB_min hC_pos hA ht_le (by norm_num)
  have hB_frac : (B_tail.card : ℝ) / ((10 ^ 8 : ℕ) : ℝ) ≤ 1 / 100 := by
    have hcard : (B_tail.card : ℝ) ≤ ((10 ^ 6 : ℕ) : ℝ) := by exact_mod_cast hB_card
    have hL : (0 : ℝ) < ((10 ^ 8 : ℕ) : ℝ) := by positivity
    rw [div_le_iff₀ hL]
    push_cast at hcard ⊢
    linarith
  have hthird : (1 / 3 : ℝ) / (1 - 1 / 3) = 1 / 2 := by norm_num
  rw [hthird] at hmain
  linarith

/-! ## Part 3: Pure-Kernel Proof of `10 ^ 1936274 < 2 ^ 6432163` and Section 3 Transfer -/

/-- Partial Taylor polynomial `2 * ∑_{k < N} x ^ (2k + 1) / (2k + 1)` approximating
`log ((1 + x) / (1 - x))`. -/
noncomputable def atanhPoly (N : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range N, (2 : ℝ) * x ^ (2 * k + 1) / (2 * k + 1 : ℝ)

private theorem geom_even_sum_mul (t : ℝ) :
    ∀ N : ℕ, (1 - t ^ 2) * (∑ k ∈ Finset.range N, t ^ (2 * k)) = 1 - t ^ (2 * N)
  | 0 => by simp
  | N + 1 => by
    rw [Finset.sum_range_succ, mul_add, geom_even_sum_mul t N]
    have hpow : t ^ (2 * (N + 1)) = t ^ (2 * N) * t ^ 2 :=
      pow_add t (2 * N) 2
    rw [hpow]
    ring

private theorem hasDerivAt_atanhPoly (N : ℕ) (t : ℝ) :
    HasDerivAt (atanhPoly N) (∑ k ∈ Finset.range N, (2 : ℝ) * t ^ (2 * k)) t := by
  unfold atanhPoly
  have hsum := HasDerivAt.fun_sum (u := Finset.range N)
    (A := fun k (x : ℝ) => (2 : ℝ) * x ^ (2 * k + 1) / (2 * k + 1 : ℝ))
    (A' := fun k => (2 : ℝ) * t ^ (2 * k))
    (x := t) fun k _ => by
      have hp : HasDerivAt (fun x : ℝ => x ^ (2 * k + 1))
          (((2 * k + 1 : ℕ) : ℝ) * t ^ (2 * k)) t := by
        simpa using hasDerivAt_pow (2 * k + 1) t
      have hm := hp.const_mul (2 : ℝ)
      have hd := hm.div_const ((2 * k + 1 : ℝ))
      have hne : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
      convert hd using 1
      push_cast
      field_simp [hne]
  exact hsum

private theorem hasDerivAt_log_ratio {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    HasDerivAt (fun x : ℝ => Real.log (1 + x) - Real.log (1 - x)) (2 / (1 - t ^ 2)) t := by
  have h1 : HasDerivAt (fun x : ℝ => 1 + x) 1 t := (hasDerivAt_id t).const_add 1
  have h2 : HasDerivAt (fun x : ℝ => 1 - x) (-1) t := by
    simpa using (hasDerivAt_id t).const_sub 1
  have hl1 : HasDerivAt (fun x : ℝ => Real.log (1 + x)) (1 / (1 + t)) t :=
    h1.log (by linarith)
  have hl2 : HasDerivAt (fun x : ℝ => Real.log (1 - x)) ((-1) / (1 - t)) t :=
    h2.log (by linarith)
  convert hl1.sub hl2 using 1
  have h1t : 1 + t ≠ 0 := by linarith
  have h2t : 1 - t ≠ 0 := by linarith
  have hsq : 1 - t ^ 2 ≠ 0 := by nlinarith
  field_simp [h1t, h2t, hsq]
  ring

/-- Elementary lower bound: for `0 ≤ x < 1` and any `N : ℕ`,
`atanhPoly N x ≤ Real.log ((1 + x) / (1 - x))`. -/
theorem atanhPoly_le_log_ratio {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (N : ℕ) :
    atanhPoly N x ≤ Real.log ((1 + x) / (1 - x)) := by
  let g : ℝ → ℝ := fun t => Real.log (1 + t) - Real.log (1 - t) - atanhPoly N t
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) x,
      HasDerivAt g (2 * t ^ (2 * N) / (1 - t ^ 2)) t := by
    intro t ht
    have ht0 : 0 ≤ t := ht.1
    have ht1 : t < 1 := lt_of_le_of_lt ht.2 hx1
    have hlog := hasDerivAt_log_ratio ht0 ht1
    have hpoly := hasDerivAt_atanhPoly N t
    convert hlog.sub hpoly using 1
    have hsq : 1 - t ^ 2 ≠ 0 := by nlinarith
    have hgeom := geom_even_sum_mul t N
    have hsum2 : ∑ k ∈ Finset.range N, (2 : ℝ) * t ^ (2 * k) =
        2 * ∑ k ∈ Finset.range N, t ^ (2 * k) := (Finset.mul_sum _ _ _).symm
    rw [hsum2]
    field_simp [hsq]
    linarith [hgeom]
  have hmono : MonotoneOn g (Set.Icc 0 x) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 x) ?_ ?_ ?_
    · exact fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have hmem := interior_subset ht
      rw [(hderiv t hmem).deriv]
      have ht0 : 0 ≤ t := hmem.1
      have ht1 : t < 1 := lt_of_le_of_lt hmem.2 hx1
      have hden : 0 < 1 - t ^ 2 := by nlinarith
      exact div_nonneg (mul_nonneg (by norm_num) (pow_nonneg ht0 _)) (le_of_lt hden)
  have h0x : g 0 ≤ g x := hmono ⟨le_rfl, hx0⟩ ⟨hx0, le_rfl⟩ hx0
  have hg0 : g 0 = 0 := by
    simp [g, atanhPoly]
  rw [hg0] at h0x
  have hlogeq : Real.log ((1 + x) / (1 - x)) = Real.log (1 + x) - Real.log (1 - x) :=
    Real.log_div (by linarith) (by linarith)
  rw [hlogeq]
  dsimp only [g] at h0x
  linarith

/-- Elementary upper bound: for `0 ≤ x < 1` and any `N : ℕ`,
`Real.log ((1 + x) / (1 - x)) ≤ atanhPoly N x + 2 * x ^ (2 * N + 1) / ((2 * N + 1) * (1 - x ^ 2))`. -/
theorem log_ratio_le_atanhPoly_add {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (N : ℕ) :
    Real.log ((1 + x) / (1 - x)) ≤
      atanhPoly N x + 2 * x ^ (2 * N + 1) / (((2 * N + 1 : ℕ) : ℝ) * (1 - x ^ 2)) := by
  let C : ℝ := 2 / (((2 * N + 1 : ℕ) : ℝ) * (1 - x ^ 2))
  let g : ℝ → ℝ := fun t =>
    atanhPoly N t + C * t ^ (2 * N + 1) - (Real.log (1 + t) - Real.log (1 - t))
  have hxsq : 0 < 1 - x ^ 2 := by nlinarith
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) x,
      HasDerivAt g (2 * t ^ (2 * N) / (1 - x ^ 2) - 2 * t ^ (2 * N) / (1 - t ^ 2)) t := by
    intro t ht
    have ht0 : 0 ≤ t := ht.1
    have ht1 : t < 1 := lt_of_le_of_lt ht.2 hx1
    have hpoly := hasDerivAt_atanhPoly N t
    have hrem : HasDerivAt (fun s : ℝ => C * s ^ (2 * N + 1))
        (2 * t ^ (2 * N) / (1 - x ^ 2)) t := by
      have hp : HasDerivAt (fun s : ℝ => s ^ (2 * N + 1))
          (((2 * N + 1 : ℕ) : ℝ) * t ^ (2 * N)) t := by
        simpa using hasDerivAt_pow (2 * N + 1) t
      convert hp.const_mul C using 1
      have hN : ((2 * N + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hxne : 1 - x ^ 2 ≠ 0 := ne_of_gt hxsq
      dsimp only [C]
      field_simp [hN, hxne]
    have hlog := hasDerivAt_log_ratio ht0 ht1
    convert (hpoly.add hrem).sub hlog using 1
    have hsq : 1 - t ^ 2 ≠ 0 := by nlinarith
    have hgeom := geom_even_sum_mul t N
    have hsum2 : ∑ k ∈ Finset.range N, (2 : ℝ) * t ^ (2 * k) =
        2 * ∑ k ∈ Finset.range N, t ^ (2 * k) := (Finset.mul_sum _ _ _).symm
    rw [hsum2]
    field_simp [hsq, ne_of_gt hxsq]
    nlinarith [hgeom]
  have hmono : MonotoneOn g (Set.Icc 0 x) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 x) ?_ ?_ ?_
    · exact fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have hmem := interior_subset ht
      rw [(hderiv t hmem).deriv]
      have ht0 : 0 ≤ t := hmem.1
      have htx : t ≤ x := hmem.2
      have hden_le : 1 - x ^ 2 ≤ 1 - t ^ 2 := by nlinarith
      have hdiv : 2 * t ^ (2 * N) / (1 - t ^ 2) ≤ 2 * t ^ (2 * N) / (1 - x ^ 2) :=
        div_le_div_of_nonneg_left (mul_nonneg (by norm_num) (pow_nonneg ht0 _)) hxsq hden_le
      linarith
  have h0x : g 0 ≤ g x := hmono ⟨le_rfl, hx0⟩ ⟨hx0, le_rfl⟩ hx0
  have hg0 : g 0 = 0 := by
    simp [g, atanhPoly]
  rw [hg0] at h0x
  have hlogeq : Real.log ((1 + x) / (1 - x)) = Real.log (1 + x) - Real.log (1 - x) :=
    Real.log_div (by linarith) (by linarith)
  rw [hlogeq]
  dsimp only [g, C] at h0x
  have hmul : 2 / (((2 * N + 1 : ℕ) : ℝ) * (1 - x ^ 2)) * x ^ (2 * N + 1) =
      2 * x ^ (2 * N + 1) / (((2 * N + 1 : ℕ) : ℝ) * (1 - x ^ 2)) := by ring
  linarith

/-- **Pure-Kernel Rational `log₁₀(2)` Bound for Draft 4 Section 3:**
`10 ^ 1936274 < 2 ^ 6432163`, proved unconditionally via `atanhPoly` bounds on
`log(4/3)`, `log(9/8)`, and `log(5/4)` with zero large-integer expansion. -/
theorem ten_pow_1936274_lt_two_pow_6432163 : 10 ^ 1936274 < 2 ^ 6432163 := by
  have h43 : atanhPoly 7 (1 / 7) ≤ Real.log (4 / 3 : ℝ) := by
    have h := atanhPoly_le_log_ratio (x := (1 / 7 : ℝ)) (by norm_num) (by norm_num) 7
    have heq : (1 + (1 / 7 : ℝ)) / (1 - 1 / 7) = 4 / 3 := by norm_num
    rwa [heq] at h
  have h98 : atanhPoly 5 (1 / 17) ≤ Real.log (9 / 8 : ℝ) := by
    have h := atanhPoly_le_log_ratio (x := (1 / 17 : ℝ)) (by norm_num) (by norm_num) 5
    have heq : (1 + (1 / 17 : ℝ)) / (1 - 1 / 17) = 9 / 8 := by norm_num
    rwa [heq] at h
  have h54 : Real.log (5 / 4 : ℝ) ≤
      atanhPoly 7 (1 / 9) +
        2 * (1 / 9 : ℝ) ^ 15 / (((15 : ℕ) : ℝ) * (1 - (1 / 9 : ℝ) ^ 2)) := by
    have h := log_ratio_le_atanhPoly_add (x := (1 / 9 : ℝ)) (by norm_num) (by norm_num) 7
    have heq : (1 + (1 / 9 : ℝ)) / (1 - 1 / 9) = 5 / 4 := by norm_num
    rw [heq] at h
    exact h
  have hlog2 : Real.log 2 = 2 * Real.log (4 / 3 : ℝ) + Real.log (9 / 8 : ℝ) := by
    have h2 : (2 : ℝ) = (4 / 3 : ℝ) ^ 2 * (9 / 8 : ℝ) := by norm_num
    conv_lhs => rw [h2]
    rw [Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  have hlog5 : Real.log 5 = 2 * Real.log 2 + Real.log (5 / 4 : ℝ) := by
    have h5 : (5 : ℝ) = (2 : ℝ) ^ 2 * (5 / 4 : ℝ) := by norm_num
    conv_lhs => rw [h5]
    rw [Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  have hlog10 : Real.log 10 = 3 * Real.log 2 + Real.log (5 / 4 : ℝ) := by
    have h10 : (10 : ℝ) = 2 * 5 := by norm_num
    rw [h10, Real.log_mul (by norm_num) (by norm_num), hlog5]
    ring
  have hnum : (1936274 : ℝ) * (atanhPoly 7 (1 / 9) +
        2 * (1 / 9 : ℝ) ^ 15 / (((15 : ℕ) : ℝ) * (1 - (1 / 9 : ℝ) ^ 2))) <
      (623341 : ℝ) * (2 * atanhPoly 7 (1 / 7) + atanhPoly 5 (1 / 17)) := by
    norm_num [atanhPoly, Finset.sum_range_succ]
  have hlog_ineq : (1936274 : ℝ) * Real.log 10 < (6432163 : ℝ) * Real.log 2 := by
    rw [hlog10]
    linarith [h43, h98, h54, hlog2, hnum]
  have hexp : ((10 : ℝ) ^ (1936274 : ℕ)) < ((2 : ℝ) ^ (6432163 : ℕ)) := by
    have h1 : Real.log ((10 : ℝ) ^ (1936274 : ℕ)) = (1936274 : ℝ) * Real.log 10 := by
      rw [Real.log_pow]; norm_num
    have h2 : Real.log ((2 : ℝ) ^ (6432163 : ℕ)) = (6432163 : ℝ) * Real.log 2 := by
      rw [Real.log_pow]; norm_num
    have hlt := Real.exp_lt_exp.mpr (h1.symm ▸ h2.symm ▸ hlog_ineq)
    rwa [Real.exp_log (by positivity), Real.exp_log (by positivity)] at hlt
  exact_mod_cast hexp

/-- Exact integer bit-to-totient transfer lemma:
if `10 ^ u < 2 ^ v` (`0 < u`) and `(6 * D + 5) * v ≤ 6 * B * u`, then `6 * 10 ^ D < 2 ^ B`. -/
theorem six_mul_ten_pow_lt_two_pow_of_margin {B D u v : ℕ}
    (hu : 0 < u) (hlog : 10 ^ u < 2 ^ v) (hmargin : (6 * D + 5) * v ≤ 6 * B * u) :
    6 * 10 ^ D < 2 ^ B := by
  have h66 : 6 ^ 6 < 10 ^ 5 := by decide
  have hpow_lt : (6 * 10 ^ D) ^ (6 * u) < (2 ^ B) ^ (6 * u) := by
    calc (6 * 10 ^ D) ^ (6 * u)
        = (6 ^ 6) ^ u * (10 ^ u) ^ (6 * D) := by
            rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
            congr 1; congr 1; ring
      _ < (10 ^ 5) ^ u * (10 ^ u) ^ (6 * D) := by
            refine Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_left h66 (by omega)) (by positivity)
      _ = (10 ^ u) ^ 5 * (10 ^ u) ^ (6 * D) := by
            congr 1; rw [← pow_mul, ← pow_mul, mul_comm]
      _ = (10 ^ u) ^ (6 * D + 5) := by
            rw [← pow_add, add_comm]
      _ ≤ (2 ^ v) ^ (6 * D + 5) := Nat.pow_le_pow_left (le_of_lt hlog) _
      _ = 2 ^ ((6 * D + 5) * v) := by rw [← pow_mul, mul_comm]
      _ ≤ 2 ^ (6 * B * u) := Nat.pow_le_pow_right (by decide) hmargin
      _ = (2 ^ B) ^ (6 * u) := by rw [← pow_mul]; congr 1; ring
  exact (Nat.pow_lt_pow_iff_left (by omega : 6 * u ≠ 0)).mp hpow_lt

/-- Exact integer bit-to-density transfer lemma for Case II (`12 * 10 ^ D < 2 ^ B`):
if `10 ^ u < 2 ^ v` (`0 < u`) and `(10 * D + 11) * v ≤ 10 * B * u`, then `12 * 10 ^ D < 2 ^ B`. -/
theorem twelve_mul_ten_pow_lt_two_pow_of_margin {B D u v : ℕ}
    (hu : 0 < u) (hlog : 10 ^ u < 2 ^ v) (hmargin : (10 * D + 11) * v ≤ 10 * B * u) :
    12 * 10 ^ D < 2 ^ B := by
  have h12 : 12 ^ 10 < 10 ^ 11 := by decide
  have hpow_lt : (12 * 10 ^ D) ^ (10 * u) < (2 ^ B) ^ (10 * u) := by
    calc (12 * 10 ^ D) ^ (10 * u)
        = (12 ^ 10) ^ u * (10 ^ u) ^ (10 * D) := by
            rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
            congr 1; congr 1; ring
      _ < (10 ^ 11) ^ u * (10 ^ u) ^ (10 * D) := by
            refine Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_left h12 (by omega)) (by positivity)
      _ = (10 ^ u) ^ 11 * (10 ^ u) ^ (10 * D) := by
            congr 1; rw [← pow_mul, ← pow_mul, mul_comm]
      _ = (10 ^ u) ^ (10 * D + 11) := by
            rw [← pow_add, add_comm]
      _ ≤ (2 ^ v) ^ (10 * D + 11) := Nat.pow_le_pow_left (le_of_lt hlog) _
      _ = 2 ^ ((10 * D + 11) * v) := by rw [← pow_mul, mul_comm]
      _ ≤ 2 ^ (10 * B * u) := Nat.pow_le_pow_right (by decide) hmargin
      _ = (2 ^ B) ^ (10 * u) := by rw [← pow_mul]; congr 1; ring
  exact (Nat.pow_lt_pow_iff_left (by omega : 10 * u ≠ 0)).mp hpow_lt

/-- Exact Draft 4 Case I 100B bit transfer (`6 * 332193344302 * 1936274 - (6 * D + 5) * 6432163 = 3541 > 0`). -/
theorem case1_100b_bit_transfer : 6 * 10 ^ 100000160994 < 2 ^ 332193344302 :=
  six_mul_ten_pow_lt_two_pow_of_margin (by decide) ten_pow_1936274_lt_two_pow_6432163 (by decide)

/-- Exact Draft 4 Case II 100B bit transfer (`12 * 10 ^ 100000160994 < 2 ^ 332193676061`). -/
theorem case2_100b_bit_transfer : 12 * 10 ^ 100000160994 < 2 ^ 332193676061 :=
  twelve_mul_ten_pow_lt_two_pow_of_margin (by decide) ten_pow_1936274_lt_two_pow_6432163 (by decide)

/-- **Zero-Written-Gap Section 3 Transfer Theorem for `10 ^ 100,000,160,994`:**
Eliminates EVERY written-only analytic estimate (`∑ 1/p < 1/2`, `10^1936274 < 2^6432163`,
`6 * 10^D < 2^B`, `12 * 10^D < 2^B`) from Corollary 4: given only the finite forced-prime
sets `S₁, S₂` matching the Table 1 bit sums and seed-batch decomposition, Lean 4 derives
`x > 10^100,000,160,994`, `φ(x) > 10^100,000,160,994`, and
`liminf V₁(X) / V(X) < 1 / 10 ^ 50,000,080,497`. -/
theorem hundred_billion_value_and_density_from_seed_batches
    {S₁ T₁ B₁ A₁ S₂ T₂ B₂ A₂ : Finset ℕ}
    (hS₁ : ∀ p ∈ S₁, ForcedCase1 p)
    (hS₂ : ∀ p ∈ S₂, ForcedCase2 p)
    (hbits₁ : 2 ^ 332193344302 ≤ 36 * ∏ p ∈ S₁, p ^ 2)
    (hbits₂ : 2 ^ 332193676061 ≤ 108 * ∏ p ∈ S₂, p ^ 2)
    (hcov₁ : S₁ ⊆ T₁ ∪ B₁ ∪ A₁)
    (hT₁ : ∀ s ∈ T₁, 0 < s) (ht₁ : ∑ s ∈ T₁, (1 : ℝ) / (s : ℝ) ≤ 1 / 3)
    (hB₁_min : ∀ p ∈ B₁, 10 ^ 8 ≤ p) (hB₁_card : B₁.card ≤ 10 ^ 6)
    (hA₁ : ∀ P ∈ A₁, ∃ c ∈ ({6, 12} : Finset ℕ), ∃ K ∈ T₁.powerset,
      1 ≤ K.card ∧ K.card ≤ 4 ∧ P = c * (∏ s ∈ K, s) + 1)
    (hcov₂ : S₂ ⊆ T₂ ∪ B₂ ∪ A₂)
    (hT₂ : ∀ s ∈ T₂, 0 < s) (ht₂ : ∑ s ∈ T₂, (1 : ℝ) / (s : ℝ) ≤ 1 / 3)
    (hB₂_min : ∀ p ∈ B₂, 10 ^ 8 ≤ p) (hB₂_card : B₂.card ≤ 10 ^ 6)
    (hA₂ : ∀ P ∈ A₂, ∃ c ∈ ({6, 18} : Finset ℕ), ∃ K ∈ T₂.powerset,
      1 ≤ K.card ∧ K.card ≤ 4 ∧ P = c * (∏ s ∈ K, s) + 1) :
    (∀ x : ℕ, IsCarmichaelCounterexample x →
      10 ^ 100000160994 < x ∧ 10 ^ 100000160994 < Nat.totient x) ∧
    Filter.liminf (fun X : ℕ => ((V1 X : ℝ) / (V X : ℝ))) Filter.atTop <
      1 / (10 : ℝ) ^ 50000080497 := by
  have hrec₁ : ∑ p ∈ S₁, (1 : ℝ) / (p : ℝ) < 1 / 2 :=
    reciprocal_sum_lt_half_of_seed_batch hcov₁ hT₁ hB₁_min hB₁_card (Or.inl rfl) hA₁ ht₁
  have hrec₂ : ∑ p ∈ S₂, (1 : ℝ) / (p : ℝ) < 1 / 2 :=
    reciprocal_sum_lt_half_of_seed_batch hcov₂ hT₂ hB₂_min hB₂_card (Or.inr rfl) hA₂ ht₂
  have hbig₁ : 6 * 10 ^ (2 * 50000080497) < 36 * ∏ p ∈ S₁, p ^ 2 :=
    lt_of_lt_of_le (by simpa [show 2 * 50000080497 = 100000160994 by decide] using case1_100b_bit_transfer)
      hbits₁
  have hbig₂ : 12 * 10 ^ (2 * 50000080497) < 108 * ∏ p ∈ S₂, p ^ 2 :=
    lt_of_lt_of_le (by simpa [show 2 * 50000080497 = 100000160994 by decide] using case2_100b_bit_transfer)
      hbits₂
  have ⟨hphi, hdens⟩ :=
    corollary_value_and_density_transfer (H := 50000080497) hS₁ hS₂ hbig₁ hbig₂ hrec₁ hrec₂
  refine ⟨fun x hx => ?_, hdens⟩
  have hm : 10 ^ 100000160994 < Nat.totient x := by
    simpa [show 2 * 50000080497 = 100000160994 by decide] using hphi x hx
  have hle : Nat.totient x ≤ x := Nat.totient_le x
  exact ⟨lt_of_lt_of_le hm hle, hm⟩

/-! ## Part 4: Unconditional Pure-Kernel In-Kernel Totient-Value & Tightened Bounds -/

/-- Pure prime-extraction pass of `evalLadder` (skips Lucas checks to extract the exact
prime list from an already-verified `evalLadder` receipt in milliseconds). -/
def evalLayerPrimes (window : List ℕ) : List LadderStep → List ℕ
  | [] => []
  | st :: sts =>
    (st.mult * (maskSublist st.mask window).prod + 1) :: evalLayerPrimes window sts

/-- Multi-layer prime-extraction pass matching `evalLadderAux`. -/
def evalLadderPrimesAux : List ℕ → List (List LadderStep) → List ℕ
  | acc, [] => acc
  | acc, layer :: layers =>
    let window := acc.drop (acc.length - 16)
    evalLadderPrimesAux (acc ++ evalLayerPrimes window layer) layers

/-- Extract the exact prime list produced by `evalLadder` without repeating Lucas tests. -/
def evalLadderPrimes (layers : List (List LadderStep)) : List ℕ :=
  evalLadderPrimesAux [] layers

private theorem evalStep_eq_some_imp {allowedMult2 : ℕ} {window : List ℕ}
    {st : LadderStep} {p : ℕ}
    (h : evalStep allowedMult2 window st = some p) :
    p = st.mult * (maskSublist st.mask window).prod + 1 := by
  unfold evalStep at h
  dsimp only at h
  split_ifs at h
  exact (Option.some.inj h).symm

private theorem evalLayer_eq_some_imp {allowedMult2 : ℕ} {window : List ℕ} :
    ∀ {layer : List LadderStep} {ps : List ℕ},
      evalLayer allowedMult2 window layer = some ps → ps = evalLayerPrimes window layer
  | [], ps, h => by
    simp [evalLayer, evalLayerPrimes] at h ⊢
    exact h
  | st :: sts, ps, h => by
    unfold evalLayer at h
    cases hs : evalStep allowedMult2 window st with
    | none => simp [hs] at h
    | some p =>
      cases hl : evalLayer allowedMult2 window sts with
      | none => simp [hs, hl] at h
      | some rest =>
        simp [hs, hl] at h
        subst h
        simp [evalLayerPrimes, evalStep_eq_some_imp hs, evalLayer_eq_some_imp hl]

private theorem evalLadderAux_eq_some_imp {allowedMult2 : ℕ} :
    ∀ {layers : List (List LadderStep)} {acc ps : List ℕ},
      evalLadderAux allowedMult2 acc layers = some ps → ps = evalLadderPrimesAux acc layers
  | [], acc, ps, h => by
    unfold evalLadderAux at h
    split_ifs at h
    simp only [Option.some.injEq] at h
    simpa [evalLadderPrimesAux] using h.symm
  | layer :: layers, acc, ps, h => by
    unfold evalLadderAux at h
    dsimp only at h
    split_ifs at h with hinc
    cases hl : evalLayer allowedMult2 (acc.drop (acc.length - 16)) layer with
    | none => simp [hl] at h
    | some newPs =>
      rw [hl] at h
      dsimp only at h
      have hnew := evalLayer_eq_some_imp hl
      rw [hnew] at h
      unfold evalLadderPrimesAux
      exact evalLadderAux_eq_some_imp h

/-- Whenever `evalLadder` succeeds with `some ps`, `ps` equals `evalLadderPrimes layers`. -/
theorem evalLadder_eq_evalLadderPrimes {allowedMult2 : ℕ} {layers : List (List LadderStep)}
    {ps : List ℕ} (h : evalLadder allowedMult2 layers = some ps) :
    ps = evalLadderPrimes layers :=
  evalLadderAux_eq_some_imp h

private theorem splitChunks_map_snd :
    ∀ {specs : List (ℕ × ℕ)} {ps : List ℕ} {cs : List (List ℕ × ℕ)},
      splitChunks specs ps = some cs → cs.map Prod.snd = specs.map Prod.snd
  | [], [], cs, h => by simp [splitChunks] at h; subst h; rfl
  | [], _ :: _, _, h => by simp [splitChunks] at h
  | (cnt, bc) :: specs, ps, cs, h => by
    unfold splitChunks at h
    cases hlen : Nat.ble cnt ps.length
    · simp [hlen] at h
    · simp only [hlen, ↓reduceIte] at h
      cases hrest : splitChunks specs (ps.drop cnt) with
      | none => simp [hrest] at h
      | some cs' =>
        simp [hrest] at h
        subst h
        simp [splitChunks_map_snd hrest]

private theorem checkChunks_prod_sq_ge :
    ∀ {cs : List (List ℕ × ℕ)},
      checkChunks cs = true →
      2 ^ (cs.map Prod.snd).sum ≤ ((cs.map Prod.fst).flatten.prod) ^ 2
  | [], _ => by simp
  | (c, bc) :: cs, h => by
    simp only [checkChunks, Bool.and_eq_true, Nat.ble_eq] at h
    simp only [List.map_cons, List.sum_cons, List.flatten_cons, List.prod_append, mul_pow, pow_add]
    exact Nat.mul_le_mul h.1 (checkChunks_prod_sq_ge h.2)

/-- Extract exact bit sum and `ForcedCase1` prime set from an already-verified Case I ladder. -/
theorem case1_ladder_bits_and_primes {b0 p10 q10 targetDigits : ℕ}
    {layers : List (List LadderStep)} {specs : List (ℕ × ℕ)}
    (hb0 : 2 ^ b0 ≤ 36)
    (hcheck : checkCaseLadder 12 b0 p10 q10 targetDigits layers specs = true) :
    let ps := evalLadderPrimes layers
    ps.Nodup ∧
    (∀ p ∈ ps.toFinset, ForcedCase1 p) ∧
    2 ^ (b0 + (specs.map Prod.snd).sum) ≤ 36 * ∏ p ∈ ps.toFinset, p ^ 2 := by
  unfold checkCaseLadder at hcheck
  simp only [Bool.and_eq_true, Nat.ble_eq] at hcheck
  rcases hcheck with ⟨_, hrest⟩
  cases hev : evalLadder 12 layers with
  | none => rw [hev] at hrest; simp at hrest
  | some ps =>
    rw [hev] at hrest
    dsimp only at hrest
    cases hsp : splitChunks specs ps with
    | none => rw [hsp] at hrest; simp at hrest
    | some cs =>
      rw [hsp] at hrest
      dsimp only at hrest
      simp only [Bool.and_eq_true, Nat.ble_eq] at hrest
      have hps_eq : ps = evalLadderPrimes layers := evalLadder_eq_evalLadderPrimes hev
      have ⟨hps_nd, hps_f⟩ := evalLadder_case1_sound hev
      have hflat := splitChunks_flatten hsp
      have hsnd := splitChunks_map_snd hsp
      have hprod_ge := checkChunks_prod_sq_ge hrest.1
      rw [hsnd, hflat] at hprod_ge
      rw [← hps_eq]
      refine ⟨hps_nd, fun p hp => hps_f p (List.mem_toFinset.mp hp), ?_⟩
      have hsq : (∏ p ∈ ps.toFinset, p ^ 2) = ps.prod ^ 2 := by
        rw [Finset.prod_pow, prod_toFinset_eq_list_prod hps_nd]
      rw [hsq, pow_add]
      exact Nat.mul_le_mul hb0 hprod_ge

/-- Extract exact bit sum and `ForcedCase2` prime set from an already-verified Case II ladder. -/
theorem case2_ladder_bits_and_primes {b0 p10 q10 targetDigits : ℕ}
    {layers : List (List LadderStep)} {specs : List (ℕ × ℕ)}
    (hb0 : 2 ^ b0 ≤ 108)
    (hcheck : checkCaseLadder 18 b0 p10 q10 targetDigits layers specs = true) :
    let ps := evalLadderPrimes layers
    ps.Nodup ∧
    (∀ p ∈ ps.toFinset, ForcedCase2 p) ∧
    2 ^ (b0 + (specs.map Prod.snd).sum) ≤ 108 * ∏ p ∈ ps.toFinset, p ^ 2 := by
  unfold checkCaseLadder at hcheck
  simp only [Bool.and_eq_true, Nat.ble_eq] at hcheck
  rcases hcheck with ⟨_, hrest⟩
  cases hev : evalLadder 18 layers with
  | none => rw [hev] at hrest; simp at hrest
  | some ps =>
    rw [hev] at hrest
    dsimp only at hrest
    cases hsp : splitChunks specs ps with
    | none => rw [hsp] at hrest; simp at hrest
    | some cs =>
      rw [hsp] at hrest
      dsimp only at hrest
      simp only [Bool.and_eq_true, Nat.ble_eq] at hrest
      have hps_eq : ps = evalLadderPrimes layers := evalLadder_eq_evalLadderPrimes hev
      have ⟨hps_nd, hps_f⟩ := evalLadder_case2_sound hev
      have hflat := splitChunks_flatten hsp
      have hsnd := splitChunks_map_snd hsp
      have hprod_ge := checkChunks_prod_sq_ge hrest.1
      rw [hsnd, hflat] at hprod_ge
      rw [← hps_eq]
      refine ⟨hps_nd, fun p hp => hps_f p (List.mem_toFinset.mp hp), ?_⟩
      have hsq : (∏ p ∈ ps.toFinset, p ^ 2) = ps.prod ^ 2 := by
        rw [Finset.prod_pow, prod_toFinset_eq_list_prod hps_nd]
      rw [hsq, pow_add]
      exact Nat.mul_le_mul hb0 hprod_ge

/-- Exact small rational `log₁₀(2)` lower bound `10 ^ 59 < 2 ^ 196` (exponent 196 < 256). -/
theorem ten_pow_59_lt_two_pow_196 : 10 ^ 59 < 2 ^ 196 := by decide

/-- Pure-kernel ceiling sum of the 81 Case I ladder primes (`26,663 < 50,000`). -/
theorem case1_ladder_ceilSum_lt :
    listCeilSum 100000 (evalLadderPrimes case1Layers10000) < 50000 := by decide

/-- Pure-kernel ceiling sum of the 80 Case II ladder primes (`22,828 < 50,000`). -/
theorem case2_ladder_ceilSum_lt :
    listCeilSum 100000 (evalLadderPrimes case2Layers10000) < 50000 := by decide

/-- Exact bit sum of the 81-prime Case I ladder (`34,024` bits). -/
theorem case1_ladder_bits_eq : 5 + (case1Chunks10000.map Prod.snd).sum = 34024 := by decide

/-- Exact bit sum of the 80-prime Case II ladder (`33,616` bits). -/
theorem case2_ladder_bits_eq : 6 + (case2Chunks10000.map Prod.snd).sum = 33616 := by decide

/-- Unconditional pure-kernel reciprocal-sum bound for the 81 Case I ladder primes (`< 1/2`). -/
theorem case1_ladder_reciprocal_sum_lt_half :
    ∑ p ∈ (evalLadderPrimes case1Layers10000).toFinset, (1 : ℝ) / (p : ℝ) < 1 / 2 := by
  have ⟨hnd, hf, _⟩ := case1_ladder_bits_and_primes (by decide) check_case1_10240
  have hpos : ∀ p ∈ evalLadderPrimes case1Layers10000, 0 < p := fun p hp =>
    (forcedCase1_prime_ge_five (hf p (List.mem_toFinset.mpr hp))).1.pos
  have h := sum_inv_toFinset_lt_of_listCeilSum (by decide : 0 < 100000) hnd hpos
    case1_ladder_ceilSum_lt
  linarith [show ((50000 : ℕ) : ℝ) / ((100000 : ℕ) : ℝ) = 1 / 2 by norm_num]

/-- Unconditional pure-kernel reciprocal-sum bound for the 80 Case II ladder primes (`< 1/2`). -/
theorem case2_ladder_reciprocal_sum_lt_half :
    ∑ p ∈ (evalLadderPrimes case2Layers10000).toFinset, (1 : ℝ) / (p : ℝ) < 1 / 2 := by
  have ⟨hnd, hf, _⟩ := case2_ladder_bits_and_primes (by decide) check_case2_10117
  have hpos : ∀ p ∈ evalLadderPrimes case2Layers10000, 0 < p := fun p hp =>
    (forcedCase2_prime_ge_five (hf p (List.mem_toFinset.mpr hp))).1.pos
  have h := sum_inv_toFinset_lt_of_listCeilSum (by decide : 0 < 100000) hnd hpos
    case2_ladder_ceilSum_lt
  linarith [show ((50000 : ℕ) : ℝ) / ((100000 : ℕ) : ℝ) = 1 / 2 by norm_num]

/-- **Unconditional Pure-Kernel Case I Totient-Value Bound (`10 ^ 10240 < φ(x)`):**
Directly discharges the reciprocal-sum hypothesis inside Lean 4's pure kernel. -/
theorem carmichael_case1_totient_gt_10_pow_10240 {x : ℕ}
    (hx : IsCarmichaelCounterexample x) (h27 : ¬ 27 ∣ x) :
    10 ^ 10240 < Nat.totient x := by
  have ⟨_, hf, hbits⟩ := case1_ladder_bits_and_primes (by decide) check_case1_10240
  rw [case1_ladder_bits_eq] at hbits
  have hbig : 6 * 10 ^ 10240 < 2 ^ 34024 :=
    six_mul_ten_pow_lt_two_pow_of_margin (by decide) ten_pow_59_lt_two_pow_196 (by decide)
  have hSx : ∀ p ∈ (evalLadderPrimes case1Layers10000).toFinset,
      Nat.Prime p ∧ 5 ≤ p ∧ p ^ 2 ∣ x :=
    fun p hp => forcedCase1_sound hx h27 (hf p hp)
  have hdvd : 36 * ∏ p ∈ (evalLadderPrimes case1Layers10000).toFinset, p ^ 2 ∣ x := by
    simpa [show 4 * 9 = 36 by decide] using base_mul_prod_sq_dvd_case1 hx _ hSx
  exact totient_value_gt_of_forced_primes hx.1 (Or.inl rfl)
    (fun p hp => forcedCase1_prime_ge_five (hf p hp)) hdvd
    (le_of_lt (lt_of_lt_of_le hbig hbits)) case1_ladder_reciprocal_sum_lt_half

/-- **Unconditional Pure-Kernel Case II Totient-Value Bound (`10 ^ 10118 < φ(x)`):**
Directly discharges the reciprocal-sum hypothesis inside Lean 4's pure kernel. -/
theorem carmichael_case2_totient_gt_10_pow_10118 {x : ℕ}
    (hx : IsCarmichaelCounterexample x) (h27 : 27 ∣ x) :
    10 ^ 10118 < Nat.totient x := by
  have ⟨_, hf, hbits⟩ := case2_ladder_bits_and_primes (by decide) check_case2_10117
  rw [case2_ladder_bits_eq] at hbits
  have hbig : 6 * 10 ^ 10118 < 2 ^ 33616 :=
    six_mul_ten_pow_lt_two_pow_of_margin (by decide) ten_pow_59_lt_two_pow_196 (by decide)
  have hSx : ∀ p ∈ (evalLadderPrimes case2Layers10000).toFinset,
      Nat.Prime p ∧ 5 ≤ p ∧ p ^ 2 ∣ x :=
    fun p hp => forcedCase2_sound hx h27 (hf p hp)
  have hdvd : 108 * ∏ p ∈ (evalLadderPrimes case2Layers10000).toFinset, p ^ 2 ∣ x := by
    simpa [show 4 * 27 = 108 by decide] using base_mul_prod_sq_dvd_case2 hx h27 _ hSx
  exact totient_value_gt_of_forced_primes hx.1 (Or.inr rfl)
    (fun p hp => forcedCase2_prime_ge_five (hf p hp)) hdvd
    (le_of_lt (lt_of_lt_of_le hbig hbits)) case2_ladder_reciprocal_sum_lt_half

/-- **Unconditional Pure-Kernel Combined Totient-Value and Density Theorem (`10^10118 < φ(x)`
and `liminf V₁(X)/V(X) < 10^-5059`):**
Instantiates `corollary_value_and_density_transfer` completely inside Lean 4's pure kernel. -/
theorem carmichael_in_kernel_value_and_density_10118 :
    (∀ x : ℕ, IsCarmichaelCounterexample x → 10 ^ 10118 < Nat.totient x) ∧
    Filter.liminf (fun X : ℕ => ((V1 X : ℝ) / (V X : ℝ))) Filter.atTop <
      1 / (10 : ℝ) ^ 5059 := by
  have ⟨_, hf₁, hbits₁⟩ := case1_ladder_bits_and_primes (by decide) check_case1_10240
  have ⟨_, hf₂, hbits₂⟩ := case2_ladder_bits_and_primes (by decide) check_case2_10117
  rw [case1_ladder_bits_eq] at hbits₁
  rw [case2_ladder_bits_eq] at hbits₂
  have hbig₁ : 6 * 10 ^ (2 * 5059) < 36 * ∏ p ∈ (evalLadderPrimes case1Layers10000).toFinset, p ^ 2 :=
    lt_of_lt_of_le
      (six_mul_ten_pow_lt_two_pow_of_margin (by decide) ten_pow_59_lt_two_pow_196 (by decide))
      hbits₁
  have hbig₂ : 12 * 10 ^ (2 * 5059) < 108 * ∏ p ∈ (evalLadderPrimes case2Layers10000).toFinset, p ^ 2 :=
    lt_of_lt_of_le
      (twelve_mul_ten_pow_lt_two_pow_of_margin (by decide) ten_pow_59_lt_two_pow_196 (by decide))
      hbits₂
  simpa [show 2 * 5059 = 10118 by decide] using
    corollary_value_and_density_transfer (H := 5059) hf₁ hf₂ hbig₁ hbig₂
      case1_ladder_reciprocal_sum_lt_half case2_ladder_reciprocal_sum_lt_half

/-- **Unconditional Pure-Kernel Totient-Value Bound `10 ^ 10118 < φ(x)`**. -/
theorem carmichael_totient_gt_10_pow_10118 {x : ℕ} (hx : IsCarmichaelCounterexample x) :
    10 ^ 10118 < Nat.totient x :=
  carmichael_in_kernel_value_and_density_10118.1 x hx

/-- **Unconditional Pure-Kernel Totient-Value Bound `10 ^ 10117 < φ(x)`**
(matching Theorem 1's `10 ^ 10117 < x` unconditionally in pure-kernel Lean 4). -/
theorem carmichael_totient_gt_10_pow_10117 {x : ℕ} (hx : IsCarmichaelCounterexample x) :
    10 ^ 10117 < Nat.totient x :=
  lt_of_le_of_lt (Nat.pow_le_pow_right (by decide : 0 < 10) (by decide : 10117 ≤ 10118))
    (carmichael_totient_gt_10_pow_10118 hx)

/-- **Unconditional Pure-Kernel Tightened Density Bound `liminf V₁(X)/V(X) < 10^-5059`**
(strengthening Draft 4's `10^-5057` inside the pure kernel using the exact same 161 primes). -/
theorem carmichael_liminf_density_lt_10_pow_neg_5059 :
    Filter.liminf (fun X : ℕ => ((V1 X : ℝ) / (V X : ℝ))) Filter.atTop <
      1 / (10 : ℝ) ^ 5059 :=
  carmichael_in_kernel_value_and_density_10118.2

/-- **Unconditional Pure-Kernel Tightened Input Bound `10 ^ 10119 < x`**
(strengthening Draft 4's `10^10117` by 2 digits via `10^59 < 2^196`). -/
theorem carmichael_counterexample_gt_10_pow_10119 {x : ℕ} (hx : IsCarmichaelCounterexample x) :
    10 ^ 10119 < x := by
  have h10_lt : ∀ {B D : ℕ}, D * 196 ≤ B * 59 → 0 < D → 10 ^ D < 2 ^ B := by
    intro B D hm hD
    have hpow : (10 ^ D) ^ 59 < (2 ^ B) ^ 59 := by
      calc (10 ^ D) ^ 59 = (10 ^ 59) ^ D := by rw [← pow_mul, ← pow_mul, mul_comm]
        _ < (2 ^ 196) ^ D := Nat.pow_lt_pow_left ten_pow_59_lt_two_pow_196 (by omega)
        _ = 2 ^ (D * 196) := by rw [← pow_mul, mul_comm]
        _ ≤ 2 ^ (B * 59) := Nat.pow_le_pow_right (by decide) hm
        _ = (2 ^ B) ^ 59 := by rw [← pow_mul]
    exact (Nat.pow_lt_pow_iff_left (by decide : 59 ≠ 0)).mp hpow
  rcases carmichael_case_split hx with ⟨_, h27, _⟩ | h27
  · have ⟨_, hf, hbits⟩ := case1_ladder_bits_and_primes (by decide) check_case1_10240
    rw [case1_ladder_bits_eq] at hbits
    have hdvd : 36 * ∏ p ∈ (evalLadderPrimes case1Layers10000).toFinset, p ^ 2 ∣ x := by
      simpa [show 4 * 9 = 36 by decide] using
        base_mul_prod_sq_dvd_case1 hx _ (fun p hp => forcedCase1_sound hx h27 (hf p hp))
    have hlt : 10 ^ 10119 < 2 ^ 34024 := h10_lt (by decide) (by decide)
    exact lt_of_lt_of_le hlt (le_trans hbits (Nat.le_of_dvd hx.1 hdvd))
  · have ⟨_, hf, hbits⟩ := case2_ladder_bits_and_primes (by decide) check_case2_10117
    rw [case2_ladder_bits_eq] at hbits
    have hdvd : 108 * ∏ p ∈ (evalLadderPrimes case2Layers10000).toFinset, p ^ 2 ∣ x := by
      simpa [show 4 * 27 = 108 by decide] using
        base_mul_prod_sq_dvd_case2 hx h27 _ (fun p hp => forcedCase2_sound hx h27 (hf p hp))
    have hlt : 10 ^ 10119 < 2 ^ 33616 := h10_lt (by decide) (by decide)
    exact lt_of_lt_of_le hlt (le_trans hbits (Nat.le_of_dvd hx.1 hdvd))

end CarmichaelTotient
