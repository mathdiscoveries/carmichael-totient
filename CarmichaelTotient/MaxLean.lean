/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes
-/
module

public import CarmichaelTotient
public import CarmichaelTotient.ReciprocalSum
public import CarmichaelTotient.Seeds100B
public import CarmichaelTotient.K10ForestMain

/-!
# Max-Lean Pure-Kernel Entrypoint for Carmichael's Totient Conjecture (`8/10` Full Kernel)

Unified re-export of the Draft 4 audited library (`CarmichaelTotient`, untouched SHA-pinned
closure) together with the Max-Lean hardening modules (`0 sorry`, `0 native_decide`, zero
`set_option`, strictly standard axioms `[propext, Classical.choice, Quot.sound]`):

1. **Zero Written Section 3 Reciprocal-Sum / Transfer Gaps (`ReciprocalSum`, `Seeds100B`):**
   - `reciprocal_sum_le_of_seed_decomposition` & `reciprocal_sum_lt_half_of_seed_batch`:
     full pure-kernel formalization of the Section 3.1 seed + tail + `r`-factor reciprocal-sum
     upper bound (`< 1/2`), covering both Case I (`{6, 12}`) and Case II (`{6, 18}`).
   - `ten_pow_1936274_lt_two_pow_6432163`, `case1_100b_bit_transfer`, `case2_100b_bit_transfer`,
     `case1Seeds100B_recip_le_third`, `case2Seeds100B_recip_le_third`, and
     `hundred_billion_value_and_density_from_seed_batches`: complete pure-kernel transfer bridge
     for the 1.965B-prime external computation (`10^100,000,160,994` & `10^-50,000,080,497`).
   - Unconditional pure-kernel in-kernel totient-value & tightened bounds from the 161-prime
     ladder: `carmichael_totient_gt_10_pow_10117`, `carmichael_totient_gt_10_pow_10118`,
     `carmichael_case1_totient_gt_10_pow_10240`, `carmichael_case2_totient_gt_10_pow_10118`,
     `carmichael_counterexample_gt_10_pow_10119`, `carmichael_liminf_density_lt_10_pow_neg_5059`.
2. **Unconditional Pure-Kernel `k = 10` Descent Forest (`K10ForestMain`, `7/10 → 8/10`):**
   - `k10RungCertificate_60 : K10RungCertificate 60` (all 8,243 admissible valuation-pair roots
     discharged via 3,154 kernel-verified primes — 14 below 50 by trial division and 3,140 by
     Lucas certificates — and 1,327 compressed ray/point trees).
   - `k10_divisible_totient_ge_10_pow_60 : ∀ {m : ℕ}, IsDivisibleTotientWitness 10 m → 10 ^ 60 ≤ m`.
-/
