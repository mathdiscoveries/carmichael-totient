/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes
-/
module

public import CarmichaelTotient.K10ForestPrimes
public import CarmichaelTotient.K10ForestCover

import Mathlib.Tactic

/-!
# Unconditional Pure-Kernel `k = 10` Divisible-Preimage Bound (`m ≥ 10 ^ 60`)

Assembles the kernel-verified 3,154-prime table (`K10ForestPrimes`: 14 primes below 50 verified by
trial division and 3,140 verified by Lucas primality certificates) and all
1327 compressed ray/point descent trees (`K10ForestCert01`..`K10ForestCert41`)
covering all 8,243 admissible valuation-pair roots below `10 ^ 60` (`K10ForestCover`) to construct
`k10RungCertificate_60 : K10RungCertificate 60` and prove
`k10_divisible_totient_ge_10_pow_60` unconditionally inside Lean 4's pure kernel
(`0 sorry`, `0 native_decide`, zero `set_option`).
-/

@[expose] public section

namespace CarmichaelTotient

open CarmichaelTotient.K10Forest

private theorem allForestShardsTree_ok :
    ∀ i, checkCoverBatch getK10Prime tenPow60 (allForestShardsTree.getD [] i) = true := by
  have hall : allForestShardsTree.Forall
      (fun sh => checkCoverBatch getK10Prime tenPow60 sh = true) := by
    simp only [allForestShardsTree, BinTree.Forall,
      forestCert01_ok, forestCert02_ok, forestCert03_ok, forestCert04_ok, forestCert05_ok,
      forestCert06_ok, forestCert07_ok, forestCert08_ok, forestCert09_ok, forestCert10_ok,
      forestCert11_ok, forestCert12_ok, forestCert13_ok, forestCert14_ok, forestCert15_ok,
      forestCert16_ok, forestCert17_ok, forestCert18_ok, forestCert19_ok, forestCert20_ok,
      forestCert21_ok, forestCert22_ok, forestCert23_ok, forestCert24_ok, forestCert25_ok,
      forestCert26_ok, forestCert27_ok, forestCert28_ok, forestCert29_ok, forestCert30_ok,
      forestCert31_ok, forestCert32_ok, forestCert33_ok, forestCert34_ok, forestCert35_ok,
      forestCert36_ok, forestCert37_ok, forestCert38_ok, forestCert39_ok, forestCert40_ok,
      forestCert41_ok, and_true]
  exact BinTree.Forall.getD (P := fun sh => checkCoverBatch getK10Prime tenPow60 sh = true) rfl hall

/-- **Unconditional Pure-Kernel `K10RungCertificate 60`:**
Discharges all 8,243 admissible valuation-pair roots `(a, b)` below `10 ^ 60` inside
Lean 4's pure kernel, upgrading Draft 4 Theorem 10 from `lean_plus_cert` to `lean_kernel`. -/
theorem k10RungCertificate_60 : K10RungCertificate 60 :=
  k10RungCertificate_60_of_coverMap
    getK10Prime_zero getK10Prime_two getK10Prime_prime
    allForestShardsTree_ok
    k10_cover_hMin_ok k10_cover_vMin_ok k10_cover_pts_ok
    k10_cover_rows_02_17 k10_cover_rows_18_33 k10_cover_rows_34_49
    k10_cover_rows_50_65 k10_cover_rows_66_97

/-- **Unconditional Pure-Kernel `k = 10` Bound (`m ≥ 10 ^ 60`):**
Every totient value `m` whose positive preimages are all divisible by `10` satisfies
`10 ^ 60 ≤ m`, proved completely inside Lean 4's pure kernel with zero external certificates
and zero `native_decide`. -/
theorem k10_divisible_totient_ge_10_pow_60 {m : ℕ} (hm : IsDivisibleTotientWitness 10 m) :
    10 ^ 60 ≤ m :=
  k10_bound_from_rung_certificate k10RungCertificate_60 hm

end CarmichaelTotient
