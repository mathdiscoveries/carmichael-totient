/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes
-/
module

public import CarmichaelTotient.K10ForestChecker
public import CarmichaelTotient.Carmichael1922
public import CarmichaelTotient.ValuationTree

import Mathlib.Tactic

/-!
# Soundness of the Reflective `k = 10` Descent Forest Verifier (`K = 60`, `m ≥ 10 ^ 60`)

Proves full soundness of the `Init`-only pure-`Bool` checkers in `CarmichaelTotient.K10ForestChecker`:
1. **Prime Table Soundness (`checkPrimeBatch_sound`):**
   Every contiguous prime certificate batch passing `checkPrimeBatch` proves `Nat.Prime (pt j)`
   for every index in the batch (using `prime_of_lucas_witnesses` and `modPowFuel_eq`).
2. **Descent Tree Soundness (`checkK10Tree_sound`):**
   Every recursive `K10CertTree` passing `checkK10Tree pt tenPow60 st_abs tree = true` constructs
   a genuine `K10DescentTree st_real 60` for every runtime valuation state `st_real` dominating
   `st_abs` (simultaneously handling point roots, horizontal rays `a ≥ a₀`, and vertical rays
   `b ≥ b₀`).
3. **Root-Coverage Completeness (`checkCoverComplete_sound`, `k10RungCertificate_60_of_cover`):**
   Any family of verified `(K10CoverKind, K10CertTree)` entries whose cover kinds pass
   `checkCoverComplete tenPow60` constructs `K10RungCertificate 60` and hence unconditionally
   proves `∀ {m : ℕ}, IsDivisibleTotientWitness 10 m → 10 ^ 60 ≤ m` via
   `k10_bound_from_rung_certificate`.
-/

@[expose] public section

namespace CarmichaelTotient.K10Forest

open CarmichaelTotient

/-! ## Part 1: `BinTree` Lookup/Insert Invariants & Literal Constants -/

theorem twoPow200_eq : twoPow200 = 2 ^ 200 := by decide

theorem tenPow60_eq : tenPow60 = 10 ^ 60 := by decide

theorem BinTree.allWithKeyAux_sound {α : Type} {p : ℕ → α → Bool} {dflt : α}
    (hdflt : ∀ k, p k dflt = true) :
    ∀ (t : BinTree α) (key step idx : ℕ),
      t.allWithKeyAux p key step = true →
      p (key + step * idx) (t.getD dflt idx) = true
  | .empty, key, step, idx, _ => hdflt (key + step * idx)
  | .node _ _ _, key, step, 0, hall => by
    simp only [BinTree.allWithKeyAux, Bool.and_eq_true] at hall
    simpa [BinTree.getD] using hall.1.1
  | .node _ l r, key, step, n + 1, hall => by
    simp only [BinTree.allWithKeyAux, Bool.and_eq_true] at hall
    simp only [BinTree.getD]
    split_ifs with hpar
    · have hmod : n % 2 = 0 := beq_iff_eq.mp hpar
      set q := n / 2
      have hn : n = 2 * q := by omega
      have hkey : key + step * (n + 1) = (key + step) + 2 * step * q := by
        rw [hn]; ring
      rw [hkey]
      exact BinTree.allWithKeyAux_sound hdflt l (key + step) (2 * step) q hall.1.2
    · have hne : n % 2 ≠ 0 := fun h => hpar (beq_iff_eq.mpr h)
      set q := n / 2
      have hn : n = 2 * q + 1 := by omega
      have hkey : key + step * (n + 1) = (key + 2 * step) + 2 * step * q := by
        rw [hn]; ring
      rw [hkey]
      exact BinTree.allWithKeyAux_sound hdflt r (key + 2 * step) (2 * step) q hall.2

theorem BinTree.allWithKey_sound {α : Type} {p : ℕ → α → Bool} {dflt : α}
    (hdflt : ∀ k, p k dflt = true) {t : BinTree α}
    (hall : t.allWithKey p = true) (idx : ℕ) :
    p idx (t.getD dflt idx) = true := by
  have h := BinTree.allWithKeyAux_sound hdflt t 0 1 idx hall
  simpa using h

theorem BinTree.Forall.getD {α : Type} {P : α → Prop} {dflt : α} (hdflt : P dflt) :
    ∀ {t : BinTree α}, t.Forall P → ∀ idx, P (t.getD dflt idx)
  | .empty, _, _ => hdflt
  | .node _ _ _, ⟨hv, _, _⟩, 0 => hv
  | .node _ l r, ⟨_, hl, hr⟩, n + 1 => by
    simp only [BinTree.getD]
    split_ifs
    · exact BinTree.Forall.getD hdflt hl (n / 2)
    · exact BinTree.Forall.getD hdflt hr (n / 2)

theorem listGet4?_mem {α : Type} :
    ∀ {l : List α} {n : ℕ} {x : α}, listGet4? l n = some x → x ∈ l
  | _ :: _, 0, _, h => by
    simp only [listGet4?, Option.some.injEq] at h; subst h; exact List.mem_cons_self
  | _ :: _ :: _, 1, _, h => by
    simp only [listGet4?, Option.some.injEq] at h; subst h
    exact List.mem_cons_of_mem _ List.mem_cons_self
  | _ :: _ :: _ :: _, 2, _, h => by
    simp only [listGet4?, Option.some.injEq] at h; subst h
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  | _ :: _ :: _ :: _ :: _, 3, _, h => by
    simp only [listGet4?, Option.some.injEq] at h; subst h
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  | _ :: _ :: _ :: _ :: rest, n + 4, _, h =>
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (listGet4?_mem h))))
  | [], _, _, h => by simp [listGet4?] at h
  | [_], _ + 1, _, h => by simp [listGet4?] at h
  | [_, _], _ + 2, _, h => by simp [listGet4?] at h
  | [_, _, _], _ + 3, _, h => by simp [listGet4?] at h

/-! ## Part 2: Prime Certificate Batch Soundness -/

private theorem modPowStep1_inv (acc base exp m : ℕ) :
    let res := modPowStep1 (acc % m) base exp m
    res.1 % m = res.1 ∧
    (res.1 * res.2.1 ^ res.2.2) % m = (acc * base ^ exp) % m ∧
    res.2.2 = exp / 2 := by
  unfold modPowStep1
  by_cases h0 : exp = 0
  · subst h0
    simp
  · simp only [h0, beq_iff_eq, ↓reduceIte]
    by_cases hodd : exp % 2 = 1
    · simp only [hodd, ↓reduceIte]
      refine ⟨Nat.mod_mod _ _, ?_, trivial⟩
      have hacc : (acc % m * base) % m = (acc * base) % m := by
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      have hpow : ((base * base) % m) ^ (exp / 2) % m = (base * base) ^ (exp / 2) % m :=
        (Nat.pow_mod (base * base) (exp / 2) m).symm
      rw [Nat.mul_mod, Nat.mod_mod, hacc, hpow, ← Nat.mul_mod]
      have hexp : exp = 2 * (exp / 2) + 1 := by omega
      congr 1
      calc acc * base * (base * base) ^ (exp / 2)
          = acc * base * (base ^ 2) ^ (exp / 2) := by rw [sq]
        _ = acc * base * base ^ (2 * (exp / 2)) := by rw [← pow_mul]
        _ = acc * (base ^ (2 * (exp / 2)) * base) := by ring
        _ = acc * base ^ (2 * (exp / 2) + 1) := by rw [← pow_succ]
        _ = acc * base ^ exp := by rw [← hexp]
    · simp only [hodd, ↓reduceIte]
      refine ⟨Nat.mod_mod _ _, ?_, trivial⟩
      have hpow : ((base * base) % m) ^ (exp / 2) % m = (base * base) ^ (exp / 2) % m :=
        (Nat.pow_mod (base * base) (exp / 2) m).symm
      rw [Nat.mul_mod, Nat.mod_mod, hpow, ← Nat.mul_mod]
      have hexp : exp = 2 * (exp / 2) := by omega
      congr 1
      calc acc * (base * base) ^ (exp / 2)
          = acc * (base ^ 2) ^ (exp / 2) := by rw [sq]
        _ = acc * base ^ (2 * (exp / 2)) := by rw [← pow_mul]
        _ = acc * base ^ exp := by rw [← hexp]

theorem modPowAuxK10_eq :
    ∀ (k acc base exp m : ℕ), exp < 2 ^ (4 * k) →
      modPowAuxK10 k (acc % m) base exp m = (acc * base ^ exp) % m
  | 0, acc, base, exp, m, hexp => by
    have h0 : exp = 0 := by simpa using hexp
    subst h0
    simp [modPowAuxK10]
  | k + 1, acc, base, exp, m, hexp => by
    unfold modPowAuxK10
    by_cases h0 : exp = 0
    · subst h0
      simp
    · simp only [h0, beq_iff_eq, ↓reduceIte]
      have h1 := modPowStep1_inv acc base exp m
      rcases hr1 : modPowStep1 (acc % m) base exp m with ⟨a1, b1, e1⟩
      dsimp only
      rw [hr1] at h1; dsimp only at h1
      have h2 := modPowStep1_inv a1 b1 e1 m
      rw [h1.1] at h2
      rcases hr2 : modPowStep1 a1 b1 e1 m with ⟨a2, b2, e2⟩
      dsimp only
      rw [hr2] at h2; dsimp only at h2
      have h3 := modPowStep1_inv a2 b2 e2 m
      rw [h2.1] at h3
      rcases hr3 : modPowStep1 a2 b2 e2 m with ⟨a3, b3, e3⟩
      dsimp only
      rw [hr3] at h3; dsimp only at h3
      have h4 := modPowStep1_inv a3 b3 e3 m
      rw [h3.1] at h4
      rcases hr4 : modPowStep1 a3 b3 e3 m with ⟨a4, b4, e4⟩
      dsimp only
      rw [hr4] at h4; dsimp only at h4
      have hble : ∀ n : ℕ, Nat.ble 0 n = true := fun n => Nat.ble_eq_true_of_le (Nat.zero_le n)
      simp only [hble, Bool.and_self, ↓reduceIte]
      have he4 : e4 < 2 ^ (4 * k) := by
        have hpow : 2 ^ (4 * (k + 1)) = 16 * 2 ^ (4 * k) := by
          have : 4 * (k + 1) = 4 + 4 * k := by ring
          rw [this, pow_add]; norm_num
        omega
      rw [← h4.1, modPowAuxK10_eq k a4 b4 e4 m he4]
      exact h4.2.1.trans (h3.2.1.trans (h2.2.1.trans h1.2.1))

theorem modPowFuelK10_eq (fuel a e m : ℕ) (he : e < 2 ^ (4 * fuel)) :
    modPowFuelK10 fuel a e m = a ^ e % m := by
  unfold modPowFuelK10
  rw [modPowAuxK10_eq fuel 1 (a % m) e m he, one_mul, ← Nat.pow_mod]

theorem isSmallPrimeBool_sound {p : ℕ} (h : isSmallPrimeBool p = true) : Nat.Prime p := by
  have hb : 2 ≤ p ∧ p < 50 := by
    unfold isSmallPrimeBool at h
    simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at h
    exact ⟨h.1.1, h.1.2⟩
  obtain ⟨h2, h50⟩ := hb
  interval_cases p <;> first | (norm_num; done) | (exfalso; revert h; decide)

private theorem checkAndProdPF_sound {pt : ℕ → ℕ} {bound : ℕ}
    (hprev : ∀ j < bound, Nat.Prime (pt j)) :
    ∀ {pf : List (ℕ × ℕ)} {prod : ℕ},
      checkAndProdPF pt bound pf = some prod →
      ∀ q : ℕ, Nat.Prime q → q ∣ prod → ∃ e, (q, e) ∈ pf.map (fun x => (pt x.1, x.2))
  | [], prod, h, q, hq, hdvd => by
    simp [checkAndProdPF] at h
    subst h
    exact absurd hdvd hq.not_dvd_one
  | (qIdx, e) :: rest, prod, h, q, hq, hdvd => by
    unfold checkAndProdPF at h
    split_ifs at h with hcond
    cases hrest : checkAndProdPF pt bound rest with
    | none => rw [hrest] at h; simp at h
    | some acc =>
      rw [hrest] at h
      simp only [Option.some.injEq] at h
      subst h
      simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at hcond
      have hpr_qIdx : Nat.Prime (pt qIdx) := hprev qIdx hcond.1
      rcases hq.dvd_mul.mp hdvd with hpow | hacc
      · have hqdvd : q ∣ pt qIdx := hq.dvd_of_dvd_pow hpow
        have heq : q = pt qIdx := (Nat.prime_dvd_prime_iff_eq hq hpr_qIdx).mp hqdvd
        exact ⟨e, by simp [heq]⟩
      · obtain ⟨e', he'⟩ := checkAndProdPF_sound hprev hrest q hq hacc
        exact ⟨e', List.mem_cons_of_mem _ he'⟩

private theorem checkLucasOrders_sound {pt : ℕ → ℕ} {p a : ℕ} :
    ∀ {pf : List (ℕ × ℕ)},
      checkLucasOrders pt p a pf = true →
      ∀ {q e : ℕ}, (q, e) ∈ pf.map (fun x => (pt x.1, x.2)) →
        modPowFuelK10 50 a ((p - 1) / q) p ≠ 1
  | [], _, _, _, hmem => by simp at hmem
  | (qIdx, e₀) :: rest, h, q, e, hmem => by
    simp only [checkLucasOrders, Bool.and_eq_true, bne_iff_ne] at h
    simp only [List.map_cons, List.mem_cons, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl⟩ | hrest
    · exact h.1
    · exact checkLucasOrders_sound h.2 hrest

/-- Soundness of a single `PrimeCert` check at index `idx`. -/
theorem checkPrimeCert_sound {pt : ℕ → ℕ} {idx : ℕ} {c : PrimeCert}
    (hprev : ∀ j < idx, Nat.Prime (pt j))
    (hchk : checkPrimeCert pt idx c = true) :
    Nat.Prime (pt idx) := by
  unfold checkPrimeCert at hchk
  simp only [Bool.and_eq_true, beq_iff_eq] at hchk
  rcases hchk with ⟨heq, hbody⟩
  rw [heq]
  split_ifs at hbody with hsmall
  · exact isSmallPrimeBool_sound hbody
  · simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hbody
    rcases hbody with ⟨⟨hc2, hlt200⟩, hrest⟩
    cases hpf : checkAndProdPF pt idx c.pf with
    | none => rw [hpf] at hrest; simp at hrest
    | some prod =>
      rw [hpf] at hrest
      simp only [Bool.and_eq_true, beq_iff_eq] at hrest
      rcases hrest with ⟨⟨hprod, hfermat⟩, hord⟩
      have hfuel : c.p - 1 < 2 ^ (4 * 50) := twoPow200_eq ▸ hlt200
      apply prime_of_lucas_witnesses hc2
      intro q hq hqdvd
      obtain ⟨e, hmem⟩ := checkAndProdPF_sound hprev hpf q hq (hprod.symm ▸ hqdvd)
      have hlt_q : (c.p - 1) / q < 2 ^ (4 * 50) := lt_of_le_of_lt (Nat.div_le_self _ _) hfuel
      refine ⟨c.witness, ?_, ?_⟩
      · rw [← modPowFuelK10_eq 50 c.witness (c.p - 1) c.p hfuel]
        exact hfermat
      · rw [← modPowFuelK10_eq 50 c.witness ((c.p - 1) / q) c.p hlt_q]
        exact checkLucasOrders_sound hord hmem

/-- **Prime Batch Soundness:**
If every prime at index `< lo` is prime and `checkPrimeBatch pt lo cs = true`,
then every prime at index `< lo + cs.length` is prime. -/
theorem checkPrimeBatch_sound {pt : ℕ → ℕ} :
    ∀ {lo : ℕ} {cs : List PrimeCert},
      (∀ j < lo, Nat.Prime (pt j)) →
      checkPrimeBatch pt lo cs = true →
      ∀ j < lo + cs.length, Nat.Prime (pt j)
  | lo, [], hprev, _, j, hj => hprev j (by simpa using hj)
  | lo, c :: cs, hprev, hchk, j, hj => by
    simp only [checkPrimeBatch, Bool.and_eq_true] at hchk
    have hlo : Nat.Prime (pt lo) := checkPrimeCert_sound hprev hchk.1
    have hprev' : ∀ i < lo + 1, Nat.Prime (pt i) := by
      intro i hi
      by_cases hil : i < lo
      · exact hprev i hil
      · have hieq : i = lo := by omega
        exact hieq ▸ hlo
    have hj' : j < (lo + 1) + cs.length := by
      simp only [List.length_cons] at hj
      omega
    exact checkPrimeBatch_sound hprev' hchk.2 j hj'

/-! ## Part 3: Reflective `K10CertTree` Soundness into `K10DescentTree` -/

/-- `st_real` dominates the checker's abstract state `st_abs`:
- exact entries match identically in `st_real`,
- non-exact entries for primes other than `2, 5` match identically in `st_real` (enabling `powerSplit`),
- non-exact entries for `2` or `5` are dominated by some exponent `k' ≥ k` in `st_real` (enabling
  horizontal rays `a ≥ a₀` and vertical rays `b ≥ b₀`). -/
def StateDominates (pt : ℕ → ℕ) (st_abs : K10State) (st_real : List ValConstraint) : Prop :=
  ∀ pIdx k ex, (pIdx, k, ex) ∈ st_abs →
    if ex then (⟨pt pIdx, k, true⟩ : ValConstraint) ∈ st_real
    else if pt pIdx ≠ 2 ∧ pt pIdx ≠ 5 then (⟨pt pIdx, k, false⟩ : ValConstraint) ∈ st_real
    else ∃ k' ex', k ≤ k' ∧ (⟨pt pIdx, k', ex'⟩ : ValConstraint) ∈ st_real

private theorem stateDominates_cons {pt : ℕ → ℕ} {st_abs : K10State}
    {st_real : List ValConstraint} {pIdx k : ℕ} {ex : Bool}
    (hdom : StateDominates pt st_abs st_real) :
    StateDominates pt ((pIdx, k, ex) :: st_abs) (⟨pt pIdx, k, ex⟩ :: st_real) := by
  intro q k' ex' hmem
  rcases List.mem_cons.mp hmem with hhead | htail
  · rcases Prod.mk.inj hhead with ⟨rfl, hke⟩
    rcases Prod.mk.inj hke with ⟨rfl, rfl⟩
    cases ex'
    · simp only [Bool.false_eq_true, ↓reduceIte]
      split_ifs
      · exact List.mem_cons_self
      · exact ⟨k', false, le_rfl, List.mem_cons_self⟩
    · simp only [↓reduceIte]
      exact List.mem_cons_self
  · have h := hdom q k' ex' htail
    cases ex'
    · simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
      split_ifs at h ⊢
      · exact List.mem_cons_of_mem _ h
      · rcases h with ⟨k'', ex'', hle, hm⟩
        exact ⟨k'', ex'', hle, List.mem_cons_of_mem _ hm⟩
    · simp only [↓reduceIte] at h ⊢
      exact List.mem_cons_of_mem _ h

private theorem stateDominates_exists_ge {pt : ℕ → ℕ} {st_abs : K10State}
    {st_real : List ValConstraint} (hdom : StateDominates pt st_abs st_real)
    {pIdx k : ℕ} {ex : Bool} (hmem : (pIdx, k, ex) ∈ st_abs) :
    ∃ k' ex', k ≤ k' ∧ (⟨pt pIdx, k', ex'⟩ : ValConstraint) ∈ st_real := by
  have h := hdom pIdx k ex hmem
  cases ex
  · simp only [Bool.false_eq_true, ↓reduceIte] at h
    split_ifs at h
    · exact ⟨k, false, le_rfl, h⟩
    · exact h
  · simp only [↓reduceIte] at h
    exact ⟨k, true, le_rfl, h⟩

private theorem mem_of_lookupState {st : K10State} {pIdx k : ℕ} {ex : Bool} :
    lookupState st pIdx = some (k, ex) → (pIdx, k, ex) ∈ st := by
  induction st with
  | nil => intro h; simp [lookupState] at h
  | cons hd tl ih =>
    rcases hd with ⟨q, k0, ex0⟩
    intro h
    unfold lookupState at h
    split_ifs at h with hq
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      simp only [beq_iff_eq] at hq
      rcases h with ⟨rfl, rfl⟩
      subst hq
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)

private theorem gt_of_isIncAux : ∀ {prev : ℕ} {xs : List ℕ} {y : ℕ},
    isIncAux prev xs = true → y ∈ xs → prev < y
  | _, [], _, _, hy => by simp at hy
  | prev, x :: xs, y, h, hy => by
    simp only [isIncAux, Bool.and_eq_true, Nat.blt_eq] at h
    rcases List.mem_cons.mp hy with rfl | hrest
    · exact h.1
    · exact lt_trans h.1 (gt_of_isIncAux h.2 hrest)

private theorem nodup_of_isIncAux : ∀ {prev : ℕ} {xs : List ℕ},
    isIncAux prev xs = true → xs.Nodup
  | _, [], _ => List.nodup_nil
  | prev, x :: xs, h => by
    simp only [isIncAux, Bool.and_eq_true, Nat.blt_eq] at h
    refine List.nodup_cons.mpr ⟨?_, nodup_of_isIncAux h.2⟩
    intro hx
    exact Nat.lt_irrefl x (gt_of_isIncAux h.2 hx)

theorem nodup_of_isInc {l : List ℕ} (h : isInc l = true) : l.Nodup := by
  cases l with
  | nil => exact List.nodup_nil
  | cons x xs =>
    exact List.nodup_cons.mpr
      ⟨fun hx => Nat.lt_irrefl x (gt_of_isIncAux h hx), nodup_of_isIncAux h⟩

theorem mem_iff_memNatList {x : ℕ} : ∀ {l : List ℕ}, memNatList x l = true ↔ x ∈ l
  | [] => by simp [memNatList]
  | y :: ys => by
    simp only [memNatList, Bool.or_eq_true, beq_iff_eq, List.mem_cons, mem_iff_memNatList]

private theorem evalDList_sound {pt : ℕ → ℕ} {st_abs : K10State} {st_real : List ValConstraint}
    (hpt : ∀ i, Nat.Prime (pt i))
    (hdom : StateDominates pt st_abs st_real) :
    ∀ {dIdxs : List ℕ} {dPs : List ℕ} {phiD : ℕ},
      evalDList pt st_abs dIdxs = some (dPs, phiD) →
      dPs.Nodup →
      (∀ q ∈ dPs, Nat.Prime q) ∧
      ∃ exp : ℕ → ℕ,
        (∀ q ∈ dPs.toFinset, 1 ≤ exp q ∧ (⟨q, exp q, true⟩ : ValConstraint) ∈ st_real) ∧
        Nat.totient (∏ q ∈ dPs.toFinset, q ^ exp q) = phiD
  | [], dPs, phiD, h, _ => by
    simp [evalDList] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨by simp, fun _ => 1, by simp, by simp⟩
  | qIdx :: rest, dPs, phiD, h, hnd => by
    unfold evalDList at h
    cases hlu : lookupState st_abs qIdx with
    | none => rw [hlu] at h; simp at h
    | some ke =>
      rcases ke with ⟨k, ex⟩
      cases ex
      · rw [hlu] at h; simp at h
      · rw [hlu] at h
        dsimp only at h
        split_ifs at h with hk1
        cases hrest : evalDList pt st_abs rest with
        | none => rw [hrest] at h; simp at h
        | some pr =>
          rcases pr with ⟨ps, phiRest⟩
          rw [hrest] at h
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          rcases List.nodup_cons.mp hnd with ⟨hnotmem, hps_nd⟩
          have hk1' : 1 ≤ k := Eq.mp Nat.ble_eq hk1
          have hmem_abs : (qIdx, k, true) ∈ st_abs := mem_of_lookupState hlu
          have hmem_real : (⟨pt qIdx, k, true⟩ : ValConstraint) ∈ st_real := by
            simpa using hdom qIdx k true hmem_abs
          have ⟨hps_pr, expRest, hexpRest, htotRest⟩ :=
            evalDList_sound hpt hdom hrest hps_nd
          have hq_pr : Nat.Prime (pt qIdx) := hpt qIdx
          refine ⟨?_, fun r => if r = pt qIdx then k else expRest r, ?_, ?_⟩
          · intro r hr
            rcases List.mem_cons.mp hr with rfl | hmr
            · exact hq_pr
            · exact hps_pr r hmr
          · intro r hr
            rw [List.toFinset_cons, Finset.mem_insert] at hr
            rcases hr with rfl | hmr
            · simp [hk1', hmem_real]
            · have hne : r ≠ pt qIdx := fun heq => hnotmem (heq ▸ List.mem_toFinset.mp hmr)
              simp only [hne, ↓reduceIte]
              exact hexpRest r hmr
          · have hnotfin : pt qIdx ∉ ps.toFinset := by simpa using hnotmem
            rw [List.toFinset_cons, Finset.prod_insert hnotfin]
            simp only [↓reduceIte]
            have hcongr : (∏ r ∈ ps.toFinset, r ^ (if r = pt qIdx then k else expRest r)) =
                ∏ r ∈ ps.toFinset, r ^ expRest r := by
              refine Finset.prod_congr rfl fun r hr => ?_
              have hne : r ≠ pt qIdx := fun heq => hnotfin (heq ▸ hr)
              simp [hne]
            rw [hcongr]
            have hcop : Nat.Coprime (pt qIdx ^ k) (∏ r ∈ ps.toFinset, r ^ expRest r) := by
              refine (Nat.Coprime.prod_right fun r hr => ?_).pow_left k
              have hne : pt qIdx ≠ r := fun heq => hnotfin (heq ▸ hr)
              have hr_pr : Nat.Prime r := hps_pr r (List.mem_toFinset.mp hr)
              exact ((Nat.coprime_primes hq_pr hr_pr).mpr hne).pow_right (expRest r)
            rw [Nat.totient_mul hcop, Nat.totient_prime_pow hq_pr hk1', htotRest]

private theorem evalEList_sound {pt : ℕ → ℕ} {st_abs : K10State} {st_real : List ValConstraint}
    {dPs : List ℕ} {expD : ℕ → ℕ} {x : ℕ}
    (hpt : ∀ i, Nat.Prime (pt i))
    (hdom : StateDominates pt st_abs st_real)
    (hx_pos : 0 < x)
    (hst : ∀ c ∈ st_real, c.holds x)
    (hdPs_pr : ∀ q ∈ dPs, Nat.Prime q)
    (hd_dvd : (∏ q ∈ dPs.toFinset, q ^ expD q) ∣ x) :
    ∀ {ePairs : List (ℕ × ℕ)} {ePs : List ℕ} {eVal : ℕ},
      evalEList pt st_abs dPs ePairs = some (ePs, eVal) →
      ePs.Nodup →
      (∀ r ∈ ePs, Nat.Prime r) ∧
      (∀ p : ℕ, Nat.Prime p → p ∣ eVal → p ∈ ePs) ∧
      eVal ∣ (x / ∏ q ∈ dPs.toFinset, q ^ expD q) / rad (x / ∏ q ∈ dPs.toFinset, q ^ expD q)
  | [], ePs, eVal, h, _ => by
    simp [evalEList] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨by simp, fun p hp hdvd => absurd hdvd hp.not_dvd_one, one_dvd _⟩
  | (qIdx, c) :: rest, ePs, eVal, h, hnd => by
    unfold evalEList at h
    dsimp only at h
    split_ifs at h with hcond
    cases hlu : lookupState st_abs qIdx with
    | none => rw [hlu] at h; simp at h
    | some ke =>
      rcases ke with ⟨k, ex⟩
      rw [hlu] at h
      dsimp only at h
      split_ifs at h with hck
      cases hrest : evalEList pt st_abs dPs rest with
      | none => rw [hrest] at h; simp at h
      | some pr =>
        rcases pr with ⟨es, eRest⟩
        rw [hrest] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        rcases List.nodup_cons.mp hnd with ⟨hnot_es, hes_nd⟩
        simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.ble_eq] at hcond
        have hnot_dPs : pt qIdx ∉ dPs := fun hm => by
          have := mem_iff_memNatList.mpr hm
          rw [hcond.1] at this
          exact Bool.false_ne_true this
        have hck' : c + 1 ≤ k := Eq.mp Nat.ble_eq hck
        have hq_pr : Nat.Prime (pt qIdx) := hpt qIdx
        have ⟨hes_pr, hes_fac, heRest_dvd⟩ :=
          evalEList_sound hpt hdom hx_pos hst hdPs_pr hd_dvd hrest hes_nd
        set d := ∏ r ∈ dPs.toFinset, r ^ expD r
        have hdw : d * (x / d) = x := Nat.mul_div_cancel' hd_dvd
        have hw_pos : 0 < x / d := Nat.pos_of_ne_zero fun h0 => by
          rw [h0, mul_zero] at hdw; omega
        -- Prove (pt qIdx) ^ (c + 1) ∣ x / d
        obtain ⟨k', ex', hkk', hm_real⟩ :=
          stateDominates_exists_ge hdom (mem_of_lookupState hlu)
        have hq_k'_x : pt qIdx ^ k' ∣ x := ValConstraint.pow_dvd_of_holds (hst _ hm_real)
        have hq_c1_x : pt qIdx ^ (c + 1) ∣ x :=
          dvd_trans (Nat.pow_dvd_pow (pt qIdx) (le_trans hck' hkk')) hq_k'_x
        have hcop_qd : Nat.Coprime (pt qIdx ^ (c + 1)) d := by
          refine (Nat.Coprime.prod_right fun r hr => ?_).pow_left (c + 1)
          have hne : pt qIdx ≠ r := fun heq => hnot_dPs (heq ▸ List.mem_toFinset.mp hr)
          have hr_pr : Nat.Prime r := hdPs_pr r (List.mem_toFinset.mp hr)
          exact ((Nat.coprime_primes hq_pr hr_pr).mpr hne).pow_right (expD r)
        have hq_c1_w : pt qIdx ^ (c + 1) ∣ x / d :=
          hcop_qd.dvd_of_dvd_mul_left (hdw.symm ▸ hq_c1_x)
        have hq_c_div : pt qIdx ^ c ∣ (x / d) / rad (x / d) :=
          prime_pow_dvd_div_rad hw_pos hq_pr hq_c1_w
        have hcop_qe : Nat.Coprime (pt qIdx ^ c) eRest := by
          refine (hq_pr.coprime_iff_not_dvd.mpr ?_).pow_left c
          intro hdvd
          exact hnot_es (hes_fac (pt qIdx) hq_pr hdvd)
        refine ⟨?_, ?_, hcop_qe.mul_dvd_of_dvd_of_dvd hq_c_div heRest_dvd⟩
        · intro r hr
          rcases List.mem_cons.mp hr with rfl | hmr
          · exact hq_pr
          · exact hes_pr r hmr
        · intro p hp hdvd
          rcases hp.dvd_mul.mp hdvd with h1 | h2
          · have heq : p = pt qIdx :=
              (Nat.prime_dvd_prime_iff_eq hp hq_pr).mp (hp.dvd_of_dvd_pow h1)
            exact heq ▸ List.mem_cons_self
          · exact List.mem_cons_of_mem _ (hes_fac p hp h2)

private theorem evalClosedLeaf_sound {pt : ℕ → ℕ} {st_abs : K10State}
    {st_real : List ValConstraint}
    (hpt : ∀ i, Nat.Prime (pt i))
    (hdom : StateDominates pt st_abs st_real) :
    ∀ {usedIdxs : List ℕ} {ps : List ℕ} {phiVal : ℕ},
      evalClosedLeaf pt st_abs usedIdxs = some (ps, phiVal) →
      ps.Nodup →
      ∃ exp : ℕ → ℕ,
        (∀ p ∈ ps.toFinset, 1 ≤ exp p ∧ ∃ ex, (⟨p, exp p, ex⟩ : ValConstraint) ∈ st_real) ∧
        phiVal ≤ ∏ p ∈ ps.toFinset, p ^ (exp p - 1) * (p - 1)
  | [], ps, phiVal, h, _ => by
    simp [evalClosedLeaf] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨fun _ => 1, by simp, by simp⟩
  | pIdx :: rest, ps, phiVal, h, hnd => by
    unfold evalClosedLeaf at h
    cases hlu : lookupState st_abs pIdx with
    | none => rw [hlu] at h; simp at h
    | some ke =>
      rcases ke with ⟨k, ex⟩
      rw [hlu] at h
      dsimp only at h
      split_ifs at h with hk1
      cases hrest : evalClosedLeaf pt st_abs rest with
      | none => rw [hrest] at h; simp at h
      | some pr =>
        rcases pr with ⟨ps', phiRest⟩
        rw [hrest] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        rcases List.nodup_cons.mp hnd with ⟨hnotmem, hps'_nd⟩
        have hk1' : 1 ≤ k := Eq.mp Nat.ble_eq hk1
        obtain ⟨k', ex', hkk', hm_real⟩ :=
          stateDominates_exists_ge hdom (mem_of_lookupState hlu)
        obtain ⟨expRest, hexpRest, hleRest⟩ := evalClosedLeaf_sound hpt hdom hrest hps'_nd
        refine ⟨fun r => if r = pt pIdx then k' else expRest r, ?_, ?_⟩
        · intro r hr
          rw [List.toFinset_cons, Finset.mem_insert] at hr
          rcases hr with rfl | hmr
          · exact ⟨by simp; omega, ex', by simpa using hm_real⟩
          · have hne : r ≠ pt pIdx := fun heq => hnotmem (heq ▸ List.mem_toFinset.mp hmr)
            simp only [hne, ↓reduceIte]
            exact hexpRest r hmr
        · have hnotfin : pt pIdx ∉ ps'.toFinset := by simpa using hnotmem
          rw [List.toFinset_cons, Finset.prod_insert hnotfin]
          simp only [↓reduceIte]
          have hcongr : (∏ r ∈ ps'.toFinset,
              r ^ ((if r = pt pIdx then k' else expRest r) - 1) * (r - 1)) =
              ∏ r ∈ ps'.toFinset, r ^ (expRest r - 1) * (r - 1) := by
            refine Finset.prod_congr rfl fun r hr => ?_
            have hne : r ≠ pt pIdx := fun heq => hnotfin (heq ▸ hr)
            simp [hne]
          rw [hcongr]
          have hpow : pt pIdx ^ (k - 1) ≤ pt pIdx ^ (k' - 1) :=
            Nat.pow_le_pow_right (hpt pIdx).pos (by omega)
          exact Nat.mul_le_mul (Nat.mul_le_mul_right _ hpow) hleRest

private theorem evalBranchPrimes_sound {pt : ℕ → ℕ} {forbidP : ℕ}
    (hpt : ∀ i, Nat.Prime (pt i)) :
    ∀ {branches : List (ℕ × K10CertTree)} {ps : List ℕ} {prodVal : ℕ},
      evalBranchPrimes pt forbidP branches = some (ps, prodVal) →
      ps.Nodup →
      (∀ P ∈ ps.toFinset, Nat.Prime P ∧ P ≠ forbidP) ∧
      (∏ P ∈ ps.toFinset, (P - 1)) = prodVal ∧
      (∀ P ∈ ps.toFinset, ∃ pIdx child, (pIdx, child) ∈ branches ∧ pt pIdx = P)
  | [], ps, prodVal, h, _ => by
    simp [evalBranchPrimes] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨by simp, by simp, by simp⟩
  | (pIdx, child) :: rest, ps, prodVal, h, hnd => by
    unfold evalBranchPrimes at h
    dsimp only at h
    split_ifs at h with hne
    cases hrest : evalBranchPrimes pt forbidP rest with
    | none => rw [hrest] at h; simp at h
    | some pr =>
      rcases pr with ⟨ps', prodRest⟩
      rw [hrest] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      rcases List.nodup_cons.mp hnd with ⟨hnotmem, hps'_nd⟩
      have hne' : pt pIdx ≠ forbidP := by simpa using hne
      have ⟨hpr', hprod', hmem'⟩ := evalBranchPrimes_sound hpt hrest hps'_nd
      have hnotfin : pt pIdx ∉ ps'.toFinset := by simpa using hnotmem
      refine ⟨?_, ?_, ?_⟩
      · intro P hP
        rw [List.toFinset_cons, Finset.mem_insert] at hP
        rcases hP with rfl | hmr
        · exact ⟨hpt pIdx, hne'⟩
        · exact hpr' P hmr
      · rw [List.toFinset_cons, Finset.prod_insert hnotfin, hprod']
      · intro P hP
        rw [List.toFinset_cons, Finset.mem_insert] at hP
        rcases hP with rfl | hmr
        · exact ⟨pIdx, child, List.mem_cons_self, rfl⟩
        · obtain ⟨qIdx, ch, hmc, hq⟩ := hmem' P hmr
          exact ⟨qIdx, ch, List.mem_cons_of_mem _ hmc, hq⟩

private theorem evalLemmaRHS_sound {pt : ℕ → ℕ} {st_abs : K10State} {st_real : List ValConstraint}
    {dIdxs : List ℕ} {ePairs : List (ℕ × ℕ)} {t : ℕ} {isFive : Bool} {rhs : ℕ}
    (hpt : ∀ i, Nat.Prime (pt i))
    (hdom : StateDominates pt st_abs st_real)
    (heval : evalLemmaRHS pt st_abs dIdxs ePairs t isFive = some rhs) :
    ∃ (D : Finset ℕ) (exp : ℕ → ℕ) (eVal : ℕ),
      (if isFive then 5 else 2) ∈ D ∧
      (∀ q ∈ D, 1 ≤ exp q ∧ (⟨q, exp q, true⟩ : ValConstraint) ∈ st_real) ∧
      ((if isFive then 2 else 5) ∉ D ∨ t = 0) ∧
      (∀ m x : ℕ, IsDivisibleTotientWitness 10 m → 0 < x → Nat.totient x = m →
        (∀ c ∈ st_real, c.holds x) →
        eVal ∣ (x / ∏ q ∈ D, q ^ exp q) / rad (x / ∏ q ∈ D, q ^ exp q)) ∧
      eVal * Nat.totient (∏ q ∈ D, q ^ exp q) = rhs := by
  unfold evalLemmaRHS at heval
  dsimp only at heval
  cases hd : evalDList pt st_abs dIdxs with
  | none => rw [hd] at heval; simp at heval
  | some dpr =>
    rcases dpr with ⟨dPs, phiD⟩
    rw [hd] at heval
    dsimp only at heval
    cases hcond : (isInc dPs && memNatList (if isFive then 5 else 2) dPs &&
        (!(memNatList (if isFive then 2 else 5) dPs) || (t == 0)))
    · rw [hcond] at heval; simp at heval
    · rw [hcond] at heval
      simp only [↓reduceIte] at heval
      cases he : evalEList pt st_abs dPs ePairs with
      | none => rw [he] at heval; simp at heval
      | some epr =>
        rcases epr with ⟨ePs, eVal⟩
        rw [he] at heval
        dsimp only at heval
        cases heinc : isInc ePs
        · rw [heinc] at heval; simp at heval
        · rw [heinc] at heval
          simp only [↓reduceIte, Option.some.injEq] at heval
          subst heval
          simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at hcond
          rcases hcond with ⟨⟨hdinc, hfull⟩, hguard⟩
          have ⟨hdPs_pr, exp, hexp, htotD⟩ := evalDList_sound hpt hdom hd (nodup_of_isInc hdinc)
          refine ⟨dPs.toFinset, exp, eVal, List.mem_toFinset.mpr (mem_iff_memNatList.mp hfull),
            hexp, ?_, ?_, by rw [htotD]⟩
          · rcases hguard with hnot | ht0
            · left
              intro hmem
              have := mem_iff_memNatList.mpr (List.mem_toFinset.mp hmem)
              rw [hnot] at this
              exact Bool.false_ne_true this
            · exact Or.inr ht0
          · intro m x _ hx_pos _ hst
            have hD_exact : ∀ q ∈ dPs.toFinset, Nat.Prime q ∧ ExactPowDvd q (exp q) x := by
              intro q hq
              have hc := hst _ (hexp q hq).2
              exact ⟨hc.1, by simpa [ValConstraint.holds] using hc.2⟩
            have hd_dvd : (∏ q ∈ dPs.toFinset, q ^ exp q) ∣ x :=
              (unitary_of_exactPowDvd_finset hD_exact).1
            exact (evalEList_sound hpt hdom hx_pos hst hdPs_pr hd_dvd he (nodup_of_isInc heinc)).2.2

private theorem applyForcedSteps_sound {pt : ℕ → ℕ} {K : ℕ}
    (hpt : ∀ i, Nat.Prime (pt i)) :
    ∀ {forced : List K10ForceStep} {st_abs st_abs' : K10State} {st_real : List ValConstraint},
      StateDominates pt st_abs st_real →
      applyForcedSteps pt st_abs forced = some st_abs' →
      (∀ st_real', StateDominates pt st_abs' st_real' → K10DescentTree st_real' K) →
      K10DescentTree st_real K
  | [], st_abs, st_abs', st_real, hdom, happ, hcont => by
    simp [applyForcedSteps] at happ
    subst happ
    exact hcont st_real hdom
  | step :: rest, st_abs, st_abs', st_real, hdom, happ, hcont => by
    unfold applyForcedSteps at happ
    cases hrhs : evalLemmaRHS pt st_abs step.dIdxs step.ePairs step.t step.isFive with
    | none => rw [hrhs] at happ; simp at happ
    | some rhs =>
      rw [hrhs] at happ
      dsimp only at happ
      cases heq : ((pt step.pIdx - 1) * (if step.isFive then 2 else 5) ^ step.t == rhs)
      · rw [heq] at happ; simp at happ
      · rw [heq] at happ
        simp only [↓reduceIte] at happ
        have heq' : (pt step.pIdx - 1) * (if step.isFive then 2 else 5) ^ step.t = rhs :=
          beq_iff_eq.mp heq
        obtain ⟨D, exp, eVal, hfull, hexp, hguard, hside, htot⟩ :=
          evalLemmaRHS_sound hpt hdom hrhs
        have hnext := applyForcedSteps_sound hpt
          (stateDominates_cons (pIdx := step.pIdx) (k := 1) (ex := false) hdom) happ hcont
        cases hfive : step.isFive
        · simp only [hfive, Bool.false_eq_true, ↓reduceIte] at hfull hguard heq'
          exact K10DescentTree.forceTwo st_real K D exp eVal step.t (pt step.pIdx)
            hfull hexp hguard hside (hpt step.pIdx) (heq'.trans htot.symm) hnext
        · simp only [hfive, ↓reduceIte] at hfull hguard heq'
          exact K10DescentTree.forceFive st_real K D exp eVal step.t (pt step.pIdx)
            hfull hexp hguard hside (hpt step.pIdx) (heq'.trans htot.symm) hnext

private theorem checkK10Branches_mem {pt : ℕ → ℕ} {target : ℕ} {st : K10State} :
    ∀ {branches : List (ℕ × K10CertTree)},
      checkK10Branches pt target st branches = true →
      ∀ {pIdx : ℕ} {child : K10CertTree}, (pIdx, child) ∈ branches →
        checkK10Tree pt target ((pIdx, 1, false) :: st) child = true
  | [], _, _, _, hmem => by simp at hmem
  | (qIdx, ch) :: rest, h, pIdx, child, hmem => by
    simp only [checkK10Branches, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hmem with hhead | htail
    · rcases Prod.mk.inj hhead with ⟨rfl, rfl⟩
      exact h.1
    · exact checkK10Branches_mem h.2 htail

/-- **Main Tree Soundness Theorem:**
Any `K10CertTree` passing `checkK10Tree pt tenPow60 st_abs tree = true` constructs
`K10DescentTree st_real 60` for every runtime valuation state `st_real` dominating `st_abs`. -/
theorem checkK10Tree_sound {pt : ℕ → ℕ} (hpt : ∀ i, Nat.Prime (pt i)) :
    ∀ (tree : K10CertTree) {st_abs : K10State} {st_real : List ValConstraint},
      StateDominates pt st_abs st_real →
      checkK10Tree pt tenPow60 st_abs tree = true →
      K10DescentTree st_real 60
  | .closed forced usedIdxs, st_abs, st_real, hdom, hchk => by
    unfold checkK10Tree at hchk
    cases happ : applyForcedSteps pt st_abs forced with
    | none => rw [happ] at hchk; simp at hchk
    | some st' =>
      rw [happ] at hchk
      dsimp only at hchk
      refine applyForcedSteps_sound hpt hdom happ fun st_real' hdom' => ?_
      cases hcl : evalClosedLeaf pt st' usedIdxs with
      | none => rw [hcl] at hchk; simp at hchk
      | some pr =>
        rcases pr with ⟨ps, phiVal⟩
        rw [hcl] at hchk
        simp only [Bool.and_eq_true, Nat.ble_eq] at hchk
        obtain ⟨exp, hexp, hle⟩ := evalClosedLeaf_sound hpt hdom' hcl (nodup_of_isInc hchk.1)
        exact K10DescentTree.closed st_real' 60 ps.toFinset exp hexp
          (le_trans (tenPow60_eq ▸ hchk.2) hle)
  | .power forced pIdx exBr succBr, st_abs, st_real, hdom, hchk => by
    unfold checkK10Tree at hchk
    cases happ : applyForcedSteps pt st_abs forced with
    | none => rw [happ] at hchk; simp at hchk
    | some st' =>
      rw [happ] at hchk
      dsimp only at hchk
      refine applyForcedSteps_sound hpt hdom happ fun st_real' hdom' => ?_
      split_ifs at hchk with hne25
      cases hlu : lookupState st' pIdx with
      | none => rw [hlu] at hchk; simp at hchk
      | some ke =>
        rcases ke with ⟨k, ex⟩
        cases ex
        · rw [hlu] at hchk
          simp only [Bool.and_eq_true] at hchk
          simp only [Bool.and_eq_true, bne_iff_ne] at hne25
          have hmem_real : (⟨pt pIdx, k, false⟩ : ValConstraint) ∈ st_real' := by
            have h := hdom' pIdx k false (mem_of_lookupState hlu)
            simpa [hne25.1, hne25.2] using h
          have ihEx := checkK10Tree_sound hpt exBr
            (stateDominates_cons (pIdx := pIdx) (k := k) (ex := true) hdom') hchk.1
          have ihSucc := checkK10Tree_sound hpt succBr
            (stateDominates_cons (pIdx := pIdx) (k := k + 1) (ex := false) hdom') hchk.2
          exact K10DescentTree.powerSplit st_real' 60 (pt pIdx) k hmem_real ihEx ihSucc
        · rw [hlu] at hchk; simp at hchk
  | .lemmaC forced dIdxs ePairs t isFive branches, st_abs, st_real, hdom, hchk => by
    unfold checkK10Tree at hchk
    cases happ : applyForcedSteps pt st_abs forced with
    | none => rw [happ] at hchk; simp at hchk
    | some st' =>
      rw [happ] at hchk
      dsimp only at hchk
      refine applyForcedSteps_sound hpt hdom happ fun st_real' hdom' => ?_
      cases hrhs : evalLemmaRHS pt st' dIdxs ePairs t isFive with
      | none => rw [hrhs] at hchk; simp at hchk
      | some rhs =>
        rw [hrhs] at hchk
        dsimp only at hchk
        cases hbp : evalBranchPrimes pt (if isFive then 5 else 2) branches with
        | none => rw [hbp] at hchk; simp at hchk
        | some pr =>
          rcases pr with ⟨ps, prodVal⟩
          rw [hbp] at hchk
          simp only [Bool.and_eq_true, beq_iff_eq] at hchk
          rcases hchk with ⟨⟨hinc, hprodEq⟩, hbrs⟩
          obtain ⟨D, exp, eVal, hfull, hexp, hguard, hside, htot⟩ :=
            evalLemmaRHS_sound hpt hdom' hrhs
          obtain ⟨hS_pr, hS_prod, hS_mem⟩ :=
            evalBranchPrimes_sound hpt hbp (nodup_of_isInc hinc)
          have hsub : ∀ P ∈ ps.toFinset, K10DescentTree (⟨P, 1, false⟩ :: st_real') 60 := by
            intro P hP
            obtain ⟨pIdx, child, hmem_br, hptP⟩ := hS_mem P hP
            have hchk_ch := checkK10Branches_mem hbrs hmem_br
            have hsz : sizeOf child < sizeOf (K10CertTree.lemmaC forced dIdxs ePairs t isFive branches) := by
              have h1 : sizeOf child < sizeOf (pIdx, child) := by simp
              have h2 : sizeOf (pIdx, child) < sizeOf branches := List.sizeOf_lt_of_mem hmem_br
              simp; omega
            rw [← hptP]
            exact checkK10Tree_sound hpt child
              (stateDominates_cons (pIdx := pIdx) (k := 1) (ex := false) hdom') hchk_ch
          cases hfive : isFive
          · simp only [hfive, Bool.false_eq_true, ↓reduceIte] at hfull hguard hprodEq hS_pr
            exact K10DescentTree.lemmaCTwo st_real' 60 D exp eVal t ps.toFinset
              hfull hexp hguard hside hS_pr (by rw [hS_prod, hprodEq, htot]) hsub
          · simp only [hfive, ↓reduceIte] at hfull hguard hprodEq hS_pr
            exact K10DescentTree.lemmaCFive st_real' 60 D exp eVal t ps.toFinset
              hfull hexp hguard hside hS_pr (by rw [hS_prod, hprodEq, htot]) hsub
termination_by tree => sizeOf tree
decreasing_by
  all_goals
    first | exact hsz | (simp_wf; try omega)

/-! ## Part 4: Cover Index Soundness & `K10RungCertificate 60` Assembly -/

/-- Exact root-coverage semantics of a `K10CoverKind` at valuation pair `(a, b)`. -/
def CoverKindCovers : K10CoverKind → ℕ → ℕ → Prop
  | .point a₀ b₀, a, b => a = a₀ ∧ b = b₀
  | .hRay a₀ b₀, a, b => a₀ ≤ a ∧ b = b₀
  | .vRay a₀ b₀, a, b => a = a₀ ∧ b₀ ≤ b

/-- When `pt 0 = 2`, `pt 2 = 5`, and `kind` covers `(a, b)`, the root state
`[⟨2, a, true⟩, ⟨5, b, true⟩]` dominates `initStateOfKind kind`. -/
theorem initStateOfKind_dominates {pt : ℕ → ℕ} (hpt2 : pt 0 = 2) (hpt5 : pt 2 = 5)
    {kind : K10CoverKind} {a b : ℕ} (hcov : CoverKindCovers kind a b) :
    StateDominates pt (initStateOfKind kind) [⟨2, a, true⟩, ⟨5, b, true⟩] := by
  cases kind with
  | point a₀ b₀ =>
    rcases hcov with ⟨rfl, rfl⟩
    intro pIdx k ex hmem
    simp only [initStateOfKind, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · simp [hpt2]
    · simp [hpt5]
  | hRay a₀ b₀ =>
    rcases hcov with ⟨hle, rfl⟩
    intro pIdx k ex hmem
    simp only [initStateOfKind, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · simp only [Bool.false_eq_true, ↓reduceIte, hpt2, ne_eq, not_true_eq_false, false_and]
      exact ⟨a, true, hle, by simp⟩
    · simp [hpt5]
  | vRay a₀ b₀ =>
    rcases hcov with ⟨rfl, hle⟩
    intro pIdx k ex hmem
    simp only [initStateOfKind, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · simp [hpt2]
    · simp only [Bool.false_eq_true, ↓reduceIte, hpt5, ne_eq, not_true_eq_false, and_false]
      exact ⟨b, true, hle, by simp⟩

theorem checkWitnessKind_sound
    {shardTree : BinTree (List (K10CoverKind × K10CertTree))}
    {shIdx entIdx : ℕ} {expected : K10CoverKind}
    (h : checkWitnessKind shardTree shIdx entIdx expected = true) :
    ∃ tree, (expected, tree) ∈ shardTree.getD [] shIdx := by
  unfold checkWitnessKind at h
  cases hget : listGet4? (shardTree.getD [] shIdx) entIdx with
  | none => simp [hget] at h
  | some entry =>
    rcases entry with ⟨k, tree⟩
    simp only [hget, beq_iff_eq] at h
    subst h
    exact ⟨tree, listGet4?_mem hget⟩

theorem coverMap_covers_sound
    {shardTree : BinTree (List (K10CoverKind × K10CertTree))} {cm : CoverMap}
    (hH : checkCoverMapHMin shardTree cm.hMin = true)
    (hV : checkCoverMapVMin shardTree cm.vMin = true)
    (hP : checkCoverMapPts shardTree cm.pts = true)
    {a b : ℕ} (ha : a < 1000) (hb : b < 1000)
    (hcov : cm.covers a b = true) :
    ∃ shIdx kind tree,
      (kind, tree) ∈ shardTree.getD [] shIdx ∧ CoverKindCovers kind a b := by
  unfold CoverMap.covers at hcov
  simp only [Bool.or_eq_true, Nat.ble_eq] at hcov
  rcases hcov with (h1 | h2) | h3
  · have hspec := BinTree.allWithKey_sound (dflt := (1000, 0, 0)) (fun _ => rfl) hH b
    rcases hget : cm.hMin.getD (1000, 0, 0) b with ⟨a₀, shIdx, entIdx⟩
    rw [hget] at h1 hspec
    dsimp only at h1 hspec
    have hnb : Nat.ble 1000 a₀ = false := by
      cases hb' : Nat.ble 1000 a₀ with
      | false => rfl
      | true => have := Eq.mp Nat.ble_eq hb'; omega
    simp only [hnb, Bool.false_eq_true, ↓reduceIte] at hspec
    obtain ⟨tree, hmem⟩ := checkWitnessKind_sound hspec
    exact ⟨shIdx, .hRay a₀ b, tree, hmem, h1, rfl⟩
  · have hspec := BinTree.allWithKey_sound (dflt := (1000, 0, 0)) (fun _ => rfl) hV a
    rcases hget : cm.vMin.getD (1000, 0, 0) a with ⟨b₀, shIdx, entIdx⟩
    rw [hget] at h2 hspec
    dsimp only at h2 hspec
    have hnb : Nat.ble 1000 b₀ = false := by
      cases hb' : Nat.ble 1000 b₀ with
      | false => rfl
      | true => have := Eq.mp Nat.ble_eq hb'; omega
    simp only [hnb, Bool.false_eq_true, ↓reduceIte] at hspec
    obtain ⟨tree, hmem⟩ := checkWitnessKind_sound hspec
    exact ⟨shIdx, .vRay a b₀, tree, hmem, rfl, h2⟩
  · have hrow := BinTree.allWithKey_sound (dflt := .empty) (fun _ => rfl) hP b
    have hcell := BinTree.allWithKey_sound (dflt := (0, 0)) (fun _ => rfl) hrow a
    rcases hget : (cm.pts.getD .empty b).getD (0, 0) a with ⟨shIdx1, entIdx⟩
    rw [hget] at h3 hcell
    dsimp only at h3 hcell
    cases shIdx1 with
    | zero => omega
    | succ shIdx =>
      dsimp only at hcell
      obtain ⟨tree, hmem⟩ := checkWitnessKind_sound hcell
      exact ⟨shIdx, .point a b, tree, hmem, rfl, rfl⟩

private theorem twoPowPow2_eq : ∀ d ≤ 7, twoPowPow2 d = 2 ^ (2 ^ d) := by
  intro d hd
  interval_cases d <;> decide

private theorem fivePowPow2_eq : ∀ d ≤ 6, fivePowPow2 d = 5 ^ (2 ^ d) := by
  intro d hd
  interval_cases d <;> decide

private theorem checkRowPow2_sound {cm : CoverMap} {target b : ℕ} :
    ∀ (d : ℕ), d ≤ 8 → ∀ (a0 val : ℕ),
      val = 2 ^ (a0 + 1) * 5 ^ (b - 1) →
      checkRowPow2 cm target b d a0 val = true →
      ∀ a, a0 ≤ a → a < a0 + 2 ^ d → 2 ^ (a + 1) * 5 ^ (b - 1) < target →
        cm.covers a b = true
  | 0, _, a0, val, hval, hchk, a, ha, ha_lt, hlt => by
    have ha_eq : a = a0 := by simp at ha_lt; omega
    subst ha_eq
    unfold checkRowPow2 at hchk
    split_ifs at hchk with hge
    · have hge' : target ≤ val := Eq.mp Nat.ble_eq hge
      omega
    · exact hchk
  | d + 1, hd, a0, val, hval, hchk, a, ha, ha_lt, hlt => by
    unfold checkRowPow2 at hchk
    split_ifs at hchk with hge
    · have hge' : target ≤ val := Eq.mp Nat.ble_eq hge
      have hmono : val ≤ 2 ^ (a + 1) * 5 ^ (b - 1) := by
        rw [hval]
        exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
      omega
    · simp only [Bool.and_eq_true] at hchk
      by_cases hleft : a < a0 + 2 ^ d
      · exact checkRowPow2_sound d (by omega) a0 val hval hchk.1 a ha hleft hlt
      · have hval' : val * twoPowPow2 d = 2 ^ ((a0 + 2 ^ d) + 1) * 5 ^ (b - 1) := by
          rw [hval, twoPowPow2_eq d (by omega)]
          have heq : 2 ^ (a0 + 1) * 2 ^ (2 ^ d) = 2 ^ ((a0 + 2 ^ d) + 1) := by
            rw [← pow_add]; congr 1; omega
          calc 2 ^ (a0 + 1) * 5 ^ (b - 1) * 2 ^ (2 ^ d)
              = (2 ^ (a0 + 1) * 2 ^ (2 ^ d)) * 5 ^ (b - 1) := by ring
            _ = 2 ^ ((a0 + 2 ^ d) + 1) * 5 ^ (b - 1) := by rw [heq]
        have ha_lt' : a < (a0 + 2 ^ d) + 2 ^ d := by
          rw [pow_succ] at ha_lt; omega
        exact checkRowPow2_sound d (by omega) (a0 + 2 ^ d) (val * twoPowPow2 d) hval' hchk.2
          a (by omega) ha_lt' hlt

private theorem checkAllRowsPow2_sound {cm : CoverMap} {target : ℕ} :
    ∀ (d : ℕ), d ≤ 7 → ∀ (b0 rowVal : ℕ),
      1 ≤ b0 →
      rowVal = 2 ^ 3 * 5 ^ (b0 - 1) →
      checkAllRowsPow2 cm target d b0 rowVal = true →
      ∀ a b, 2 ≤ a → a < 2 + 2 ^ 8 → b0 ≤ b → b < b0 + 2 ^ d →
        2 ^ (a + 1) * 5 ^ (b - 1) < target → cm.covers a b = true
  | 0, _, b0, rowVal, hb0, hval, hchk, a, b, ha, ha_lt, hb, hb_lt, hlt => by
    have hb_eq : b = b0 := by simp at hb_lt; omega
    subst hb_eq
    unfold checkAllRowsPow2 at hchk
    split_ifs at hchk with hge
    · have hge' : target ≤ rowVal := Eq.mp Nat.ble_eq hge
      have hmono : rowVal ≤ 2 ^ (a + 1) * 5 ^ (b - 1) := by
        rw [hval]
        exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
      omega
    · exact checkRowPow2_sound 8 le_rfl 2 rowVal hval hchk a ha ha_lt hlt
  | d + 1, hd, b0, rowVal, hb0, hval, hchk, a, b, ha, ha_lt, hb, hb_lt, hlt => by
    unfold checkAllRowsPow2 at hchk
    split_ifs at hchk with hge
    · have hge' : target ≤ rowVal := Eq.mp Nat.ble_eq hge
      have h2 : 2 ^ 3 ≤ 2 ^ (a + 1) := Nat.pow_le_pow_right (by decide) (by omega)
      have h5 : 5 ^ (b0 - 1) ≤ 5 ^ (b - 1) := Nat.pow_le_pow_right (by decide) (by omega)
      have hmono : rowVal ≤ 2 ^ (a + 1) * 5 ^ (b - 1) := by
        rw [hval]; exact Nat.mul_le_mul h2 h5
      omega
    · simp only [Bool.and_eq_true] at hchk
      by_cases hleft : b < b0 + 2 ^ d
      · exact checkAllRowsPow2_sound d (by omega) b0 rowVal hb0 hval hchk.1 a b ha ha_lt hb hleft hlt
      · have hval' : rowVal * fivePowPow2 d = 2 ^ 3 * 5 ^ ((b0 + 2 ^ d) - 1) := by
          rw [hval, fivePowPow2_eq d (by omega), mul_assoc, ← pow_add]
          congr 2; omega
        have hb_lt' : b < (b0 + 2 ^ d) + 2 ^ d := by
          rw [pow_succ] at hb_lt; omega
        exact checkAllRowsPow2_sound d (by omega) (b0 + 2 ^ d) (rowVal * fivePowPow2 d)
          (by omega) hval' hchk.2 a b ha ha_lt (by omega) hb_lt' hlt

private theorem k10Root60_bounds {a b : ℕ} (hroot : isK10Root 60 a b) :
    a < 200 ∧ b < 87 := by
  rcases hroot with ⟨ha2, hb2, hlt⟩
  constructor
  · by_contra hge
    have h2 : 2 ^ 200 ≤ 2 ^ (a + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    have h5 : 1 ≤ 5 ^ (b - 1) := Nat.one_le_pow _ _ (by decide)
    have hbig : 10 ^ 60 ≤ 2 ^ 200 * 1 := by
      rw [mul_one, ← twoPow200_eq, ← tenPow60_eq]
      decide
    have hmul : 2 ^ 200 * 1 ≤ 2 ^ (a + 1) * 5 ^ (b - 1) := Nat.mul_le_mul h2 h5
    omega
  · by_contra hge
    have h2 : 1 ≤ 2 ^ (a + 1) := Nat.one_le_pow _ _ (by decide)
    have h5 : 5 ^ 86 ≤ 5 ^ (b - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    have hbig : 10 ^ 60 ≤ 1 * 5 ^ 86 := by
      rw [one_mul, ← tenPow60_eq]
      decide
    have hmul : 1 * 5 ^ 86 ≤ 2 ^ (a + 1) * 5 ^ (b - 1) := Nat.mul_le_mul h2 h5
    omega

/-- Helper extracting individual entry checks from `checkCoverBatch`. -/
theorem checkCoverBatch_mem {pt : ℕ → ℕ} {target : ℕ} :
    ∀ {entries : List (K10CoverKind × K10CertTree)},
      checkCoverBatch pt target entries = true →
      ∀ e ∈ entries, checkCoverEntry pt target e = true
  | [], _, _, hmem => by simp at hmem
  | e₀ :: rest, h, e, hmem => by
    simp only [checkCoverBatch, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hmem with rfl | htail
    · exact h.1
    · exact checkCoverBatch_mem h.2 e htail

/-- **Master Pure-Kernel `K10RungCertificate 60` Assembly Theorem:**
Given a verified prime table `pt` (`pt 0 = 2`, `pt 2 = 5`, `∀ i, Nat.Prime (pt i)`), a balanced
tree of verified certificate shards `shardTree`, and a verified static `CoverMap` covering all
8,243 admissible `K = 60` roots in five row-bands, constructs `K10RungCertificate 60`
unconditionally inside Lean 4's pure kernel. -/
theorem k10RungCertificate_60_of_coverMap {pt : ℕ → ℕ}
    (hpt2 : pt 0 = 2) (hpt5 : pt 2 = 5) (hpt : ∀ i, Nat.Prime (pt i))
    {shardTree : BinTree (List (K10CoverKind × K10CertTree))}
    (hshards : ∀ i, checkCoverBatch pt tenPow60 (shardTree.getD [] i) = true)
    {cm : CoverMap}
    (hH : checkCoverMapHMin shardTree cm.hMin = true)
    (hV : checkCoverMapVMin shardTree cm.vMin = true)
    (hP : checkCoverMapPts shardTree cm.pts = true)
    (hr1 : checkAllRowsPow2 cm tenPow60 4 2 40 = true)
    (hr2 : checkAllRowsPow2 cm tenPow60 4 18 6103515625000 = true)
    (hr3 : checkAllRowsPow2 cm tenPow60 4 34 931322574615478515625000 = true)
    (hr4 : checkAllRowsPow2 cm tenPow60 4 50 142108547152020037174224853515625000 = true)
    (hr5 : checkAllRowsPow2 cm tenPow60 5 66 21684043449710088680149056017398834228515625000 = true) :
    K10RungCertificate 60 where
  trees a b hroot := by
    have ⟨ha200, hb87⟩ := k10Root60_bounds hroot
    rcases hroot with ⟨ha2, hb2, hlt⟩
    have hlt' : 2 ^ (a + 1) * 5 ^ (b - 1) < tenPow60 := tenPow60_eq.symm ▸ hlt
    have hcov : cm.covers a b = true := by
      by_cases h1 : b < 18
      · exact checkAllRowsPow2_sound 4 (by omega) 2 40 (by decide) (by decide) hr1 a b ha2 (by omega) hb2 (by omega) hlt'
      · by_cases h2 : b < 34
        · exact checkAllRowsPow2_sound 4 (by omega) 18 6103515625000 (by decide) (by decide) hr2 a b ha2 (by omega) (by omega) (by omega) hlt'
        · by_cases h3 : b < 50
          · exact checkAllRowsPow2_sound 4 (by omega) 34 931322574615478515625000 (by decide) (by decide) hr3 a b ha2 (by omega) (by omega) (by omega) hlt'
          · by_cases h4 : b < 66
            · exact checkAllRowsPow2_sound 4 (by omega) 50 142108547152020037174224853515625000 (by decide) (by decide) hr4 a b ha2 (by omega) (by omega) (by omega) hlt'
            · exact checkAllRowsPow2_sound 5 (by omega) 66 21684043449710088680149056017398834228515625000 (by decide) (by decide) hr5 a b ha2 (by omega) (by omega) (by omega) hlt'
    obtain ⟨shIdx, kind, tree, hmem, hcovers⟩ :=
      coverMap_covers_sound hH hV hP (by omega) (by omega) hcov
    have htree_ok : checkK10Tree pt tenPow60 (initStateOfKind kind) tree = true :=
      checkCoverBatch_mem (hshards shIdx) (kind, tree) hmem
    exact checkK10Tree_sound hpt tree (initStateOfKind_dominates hpt2 hpt5 hcovers) htree_ok

end CarmichaelTotient.K10Forest
