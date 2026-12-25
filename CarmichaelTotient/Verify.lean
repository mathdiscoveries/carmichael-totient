/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes
-/
module

public import CarmichaelTotient

/-!
# Unified Pure-Kernel Axiom Verification Audit for Draft 5 (`CarmichaelTotient.MaxLean`)

Prints the Lean 4 kernel axioms used by the 413 declarations listed below from the
77-file `CarmichaelTotient` import closure (176 Draft-4 declarations + 237 Max-Lean
hardening declarations = 413 queries; `CarmichaelTotient/MaxLean.lean` is the 78th
library file and is a pure re-export module without additional declarations).

Scope: this file does not query every public declaration in that closure. It omits many
public definitions, structures, inductive types, and abbreviations, among them the
certificate types `Case1Certificate`, `Case2Certificate`, `CarmichaelBoundCertificate`,
`K10DescentTree`, `K10RungCertificate`, `K10CertTree`, `PrimeCert`, and `CoverMap`; the
certificate data `carmichael1922Certificate`, `coverMap60`, `forestEntries01` to
`forestEntries41`, `primeCerts01_0` to `primeCerts15_1`, `case1Seeds100B`, and
`case2Seeds100B`; and the definitions `rad`, `V`, `V1`, and `VDiv`.

Receipt scope: the shipped `CarmichaelTotient/receipt.json` and `CarmichaelTotient/axioms.out`
are generated directly from this unified 413-query `CarmichaelTotient/Verify.lean` file
(identical to `CarmichaelTotient/VerifyDraft5.lean`), covering all 78 files in the
`CarmichaelTotient.MaxLean` import closure.

A clean audit must show ONLY Lean 4 standard axioms (`propext`, `Classical.choice`,
`Quot.sound`; zero custom or non-standard axioms) — NEVER `sorryAx`, `Lean.ofReduceBool`,
`Lean.trustCompiler`, or any custom axiom.
-/

-- Core definitions and Ford's Lemma 7.2 (Lemma72.lean)
#print axioms CarmichaelTotient.totient_even_of_ge_three
#print axioms CarmichaelTotient.totient_two_mul_odd
#print axioms CarmichaelTotient.four_dvd_counterexample
#print axioms CarmichaelTotient.rad_pos
#print axioms CarmichaelTotient.dvd_rad_of_mem_primeFactors
#print axioms CarmichaelTotient.rad_dvd_self
#print axioms CarmichaelTotient.totient_mul_of_primes_dvd
#print axioms CarmichaelTotient.totient_div_of_dvd_div_rad
#print axioms CarmichaelTotient.prime_dvd_of_ford_7_2
#print axioms CarmichaelTotient.prime_sq_dvd_of_pred_primes_dvd
#print axioms CarmichaelTotient.prime_sq_dvd_of_ford_7_2
#print axioms CarmichaelTotient.ford_lemma_7_2

-- First forced squares, Case I/II step rules, bit-sum soundness, and certificate bridge (CaseRules.lean)
#print axioms CarmichaelTotient.dvd_div_rad_of_mul_rad_dvd
#print axioms CarmichaelTotient.finset_prod_dvd_of_nat_coprime
#print axioms CarmichaelTotient.prime_pow_dvd_div_rad
#print axioms CarmichaelTotient.prod_primes_dvd_div_rad
#print axioms CarmichaelTotient.coprime_of_primes_ge_five
#print axioms CarmichaelTotient.rad_one
#print axioms CarmichaelTotient.rad_six
#print axioms CarmichaelTotient.nine_dvd_counterexample
#print axioms CarmichaelTotient.fortynine_dvd_counterexample
#print axioms CarmichaelTotient.fortythree_sq_dvd_counterexample
#print axioms CarmichaelTotient.d_one_chain_closed
#print axioms CarmichaelTotient.step_6k_plus_1
#print axioms CarmichaelTotient.step_case1_12k_plus_1
#print axioms CarmichaelTotient.step_case2_18k_plus_1
#print axioms CarmichaelTotient.thirteen_sq_dvd_case1
#print axioms CarmichaelTotient.carmichael_case_split
#print axioms CarmichaelTotient.forcedCase1_sound
#print axioms CarmichaelTotient.forcedCase2_sound
#print axioms CarmichaelTotient.base_mul_prod_sq_dvd_case1
#print axioms CarmichaelTotient.base_mul_prod_sq_dvd_case2
#print axioms CarmichaelTotient.base_mul_prod_sq_dvd
#print axioms CarmichaelTotient.prod_chunk_sq_eq_biUnion
#print axioms CarmichaelTotient.two_pow_log2_le_self
#print axioms CarmichaelTotient.digit_bound_of_bit_sum
#print axioms CarmichaelTotient.digit_bound_strict_of_bit_sum
#print axioms CarmichaelTotient.prime_of_lucas_witnesses
#print axioms CarmichaelTotient.case1_bound_from_certificate
#print axioms CarmichaelTotient.case2_bound_from_certificate
#print axioms CarmichaelTotient.carmichael_bound_from_certificate
#print axioms CarmichaelTotient.carmichael_bound_strict_from_certificate

-- Unconditional Carmichael (1922) lower bound and concrete certificate witness (Carmichael1922.lean)
#print axioms CarmichaelTotient.modPowAux_eq
#print axioms CarmichaelTotient.modPowFuel_eq
#print axioms CarmichaelTotient.mem_of_prime_dvd_list_prod
#print axioms CarmichaelTotient.prime_of_pratt_cert
#print axioms CarmichaelTotient.prime_7
#print axioms CarmichaelTotient.prime_13
#print axioms CarmichaelTotient.prime_19
#print axioms CarmichaelTotient.prime_43
#print axioms CarmichaelTotient.prime_79
#print axioms CarmichaelTotient.prime_127
#print axioms CarmichaelTotient.prime_547
#print axioms CarmichaelTotient.prime_2287
#print axioms CarmichaelTotient.prime_3319
#print axioms CarmichaelTotient.prime_101347
#print axioms CarmichaelTotient.prime_304039
#print axioms CarmichaelTotient.prime_1854763
#print axioms CarmichaelTotient.forcedCase1_7
#print axioms CarmichaelTotient.forcedCase1_43
#print axioms CarmichaelTotient.forcedCase1_13
#print axioms CarmichaelTotient.forcedCase1_79
#print axioms CarmichaelTotient.forcedCase1_547
#print axioms CarmichaelTotient.forcedCase1_3319
#print axioms CarmichaelTotient.forcedCase1_1854763
#print axioms CarmichaelTotient.forcedCase1_carmichael1922
#print axioms CarmichaelTotient.carmichael_case1_exact_dvd
#print axioms CarmichaelTotient.carmichael_case1_ge_10_pow_37
#print axioms CarmichaelTotient.forcedCase2_7
#print axioms CarmichaelTotient.forcedCase2_43
#print axioms CarmichaelTotient.forcedCase2_19
#print axioms CarmichaelTotient.forcedCase2_127
#print axioms CarmichaelTotient.forcedCase2_2287
#print axioms CarmichaelTotient.forcedCase2_101347
#print axioms CarmichaelTotient.forcedCase2_304039
#print axioms CarmichaelTotient.forcedCase2_carmichael1922
#print axioms CarmichaelTotient.carmichael_case2_exact_dvd
#print axioms CarmichaelTotient.carmichael_case2_ge_10_pow_41
#print axioms CarmichaelTotient.carmichael_counterexample_ge_10_pow_37
#print axioms CarmichaelTotient.carmichael1922Certificate_digits
#print axioms CarmichaelTotient.carmichael_counterexample_gt_10_pow_37

-- Pomerance's criterion, Klee's reduced counterexamples, and Erdős's multiplication theorem (StructuralAndPomerance.lean)
#print axioms CarmichaelTotient.totient_factorization_eq
#print axioms CarmichaelTotient.prime_dvd_totient_iff
#print axioms CarmichaelTotient.pomerance_sufficient_condition
#print axioms CarmichaelTotient.pomerance_conjecture_excludes_pomerance_numbers
#print axioms CarmichaelTotient.isReduced_of_isMinimal
#print axioms CarmichaelTotient.exists_minimal_counterexample
#print axioms CarmichaelTotient.exists_reduced_counterexample_dvd
#print axioms CarmichaelTotient.not_eight_dvd_of_reduced
#print axioms CarmichaelTotient.exact_four_dvd_of_reduced
#print axioms CarmichaelTotient.not_fermat_prime_dvd_of_reduced
#print axioms CarmichaelTotient.fermat_primes_not_dvd_of_reduced
#print axioms CarmichaelTotient.minimal_counterexample_structure
#print axioms CarmichaelTotient.erdos_mul_prime_counterexample_iff
#print axioms CarmichaelTotient.erdos_1958_totient_fiber_eq
#print axioms CarmichaelTotient.totient_eq_ten_iff
#print axioms CarmichaelTotient.erdos_1958_counterexample_step
#print axioms CarmichaelTotient.erdos_1958_infinitude_from_sieve

-- Multi-branch valuation case trees and Ford's k = 10 divisible-preimage descent (ValuationTree.lean)
#print axioms CarmichaelTotient.exactPowDvd_or_succ_pow_dvd
#print axioms CarmichaelTotient.exactPowDvd_factorization
#print axioms CarmichaelTotient.coprime_div_of_exactPowDvd
#print axioms CarmichaelTotient.unitary_of_exactPowDvd_finset
#print axioms CarmichaelTotient.totient_prod_primes
#print axioms CarmichaelTotient.ford_product_split_counterexample
#print axioms CarmichaelTotient.ValConstraint.pow_dvd_of_holds
#print axioms CarmichaelTotient.carmichaelValuationTree_sound
#print axioms CarmichaelTotient.nineteen_sq_dvd_case2
#print axioms CarmichaelTotient.step_case2b_54k_plus_1
#print axioms CarmichaelTotient.klee_three_way_case_split
#print axioms CarmichaelTotient.no_k6_witness_implies_carmichael
#print axioms CarmichaelTotient.not_totient_odd_gt_one
#print axioms CarmichaelTotient.k11_witness_110
#print axioms CarmichaelTotient.k9_witness_54
#print axioms CarmichaelTotient.k3_witness_54
#print axioms CarmichaelTotient.k10_witness_iff
#print axioms CarmichaelTotient.k10_lemma_A
#print axioms CarmichaelTotient.k10_lemma_C_five
#print axioms CarmichaelTotient.k10_lemma_C_two
#print axioms CarmichaelTotient.k10_lemma_B
#print axioms CarmichaelTotient.k10_lemma_B2
#print axioms CarmichaelTotient.k10_round1_five_force
#print axioms CarmichaelTotient.k10_round1_two_force
#print axioms CarmichaelTotient.k10_witness_ge_32000
#print axioms CarmichaelTotient.k10_nonroot_closed
#print axioms CarmichaelTotient.k10DescentTree_sound
#print axioms CarmichaelTotient.k10_bound_from_rung_certificate
#print axioms CarmichaelTotient.k10RungCertificate_4

-- Pure-kernel unconditional 10^10,000 < x bound and Lucas ladder verifier (TreeAndKleeBounds.lean)
#print axioms CarmichaelTotient.mem_maskSublist
#print axioms CarmichaelTotient.nodup_maskSublist
#print axioms CarmichaelTotient.prod_toFinset_eq_list_prod
#print axioms CarmichaelTotient.nodup_of_isStrictlyIncreasing
#print axioms CarmichaelTotient.powFactorList_eq
#print axioms CarmichaelTotient.checkPrefixSuffix_sound
#print axioms CarmichaelTotient.prime_of_ladder_step
#print axioms CarmichaelTotient.ForcedCase1.prime
#print axioms CarmichaelTotient.ForcedCase2.prime
#print axioms CarmichaelTotient.evalStep_case1_sound
#print axioms CarmichaelTotient.evalStep_case2_sound
#print axioms CarmichaelTotient.evalLadder_case1_sound
#print axioms CarmichaelTotient.evalLadder_case2_sound
#print axioms CarmichaelTotient.splitChunks_flatten
#print axioms CarmichaelTotient.exists_case1Certificate_of_ladder
#print axioms CarmichaelTotient.exists_case2Certificate_of_ladder
#print axioms CarmichaelTotient.check_case1_10240
#print axioms CarmichaelTotient.check_case2_10117
#print axioms CarmichaelTotient.exists_masaiValetteCase1Cert
#print axioms CarmichaelTotient.exists_masaiValetteCase2Cert
#print axioms CarmichaelTotient.masaiValetteCase1Cert
#print axioms CarmichaelTotient.masaiValetteCase1Cert_digits_ge
#print axioms CarmichaelTotient.masaiValetteCase2Cert
#print axioms CarmichaelTotient.masaiValetteCase2Cert_digits_ge
#print axioms CarmichaelTotient.masaiValette1982Certificate
#print axioms CarmichaelTotient.masaiValette1982Certificate_digits_ge
#print axioms CarmichaelTotient.carmichael_case1_gt_10_pow_10240
#print axioms CarmichaelTotient.carmichael_case2_gt_10_pow_10117
#print axioms CarmichaelTotient.carmichael_counterexample_gt_10_pow_10117
#print axioms CarmichaelTotient.carmichael_counterexample_gt_10_pow_10000
#print axioms CarmichaelTotient.carmichael_counterexample_gt_10_pow_1000
#print axioms CarmichaelTotient.carmichael_counterexample_gt_10_pow_400

-- Totient value transfer, Ford's Lemmas 7.4-7.5, and singleton density bound (ValueAndDensityTransfer.lean)
#print axioms CarmichaelTotient.one_sub_sum_le_prod_one_sub
#print axioms CarmichaelTotient.totient_forcedDivisor_eq_real
#print axioms CarmichaelTotient.totient_value_gt_of_forced_primes
#print axioms CarmichaelTotient.totient_mul_of_prime_dvd
#print axioms CarmichaelTotient.totient_pow_mul_eq
#print axioms CarmichaelTotient.exists_max_pow_dvd
#print axioms CarmichaelTotient.ford_lemma_7_4_7_5
#print axioms CarmichaelTotient.V_mono
#print axioms CarmichaelTotient.primeCounting_le_V
#print axioms CarmichaelTotient.V_pos
#print axioms CarmichaelTotient.V1_le_two_mul_V_div
#print axioms CarmichaelTotient.frequently_V1_div_V_lt
#print axioms CarmichaelTotient.liminf_V1_div_V_le_two_div_min
#print axioms CarmichaelTotient.forcedCase1_prime_ge_five
#print axioms CarmichaelTotient.forcedCase2_prime_ge_five
#print axioms CarmichaelTotient.corollary_value_and_density_transfer
#print axioms CarmichaelTotient.carmichael_liminf_density_lt_10_pow_neg_5057

-- ============================================================================
-- Max-Lean Hardening Modules (237 declarations)
-- ============================================================================

-- K10ForestCert01.lean (1 declarations)
#print axioms CarmichaelTotient.K10Forest.forestCert01_ok

-- K10ForestCert02.lean (1 declarations)
#print axioms CarmichaelTotient.K10Forest.forestCert02_ok

-- K10ForestCert03.lean (1 declarations)
#print axioms CarmichaelTotient.K10Forest.forestCert03_ok

-- K10ForestCert04.lean (1 declarations)
#print axioms CarmichaelTotient.K10Forest.forestCert04_ok

-- K10ForestCert05.lean (1 declarations)
#print axioms CarmichaelTotient.K10Forest.forestCert05_ok

-- K10ForestCert06.lean (1 declarations)
#print axioms CarmichaelTotient.K10Forest.forestCert06_ok

-- K10ForestCert07.lean (1 declarations)
#print axioms CarmichaelTotient.K10Forest.forestCert07_ok

-- K10ForestCert08.lean (1 declarations)
#print axioms CarmichaelTotient.K10Forest.forestCert08_ok

-- K10ForestCert09.lean (1 declarations)
#print axioms CarmichaelTotient.K10Forest.forestCert09_ok

-- K10ForestCert10.lean (1 declarations)
#print axioms CarmichaelTotient.K10Forest.forestCert10_ok

-- K10ForestCert11.lean (1 declarations)
#print axioms CarmichaelTotient.K10Forest.forestCert11_ok

-- K10ForestCert12.lean (1 declarations)
#print axioms CarmichaelTotient.K10Forest.forestCert12_ok

-- K10ForestCert13.lean (1 declarations)
#print axioms CarmichaelTotient.K10Forest.forestCert13_ok

-- K10ForestCert14.lean (1 declarations)
#print axioms CarmichaelTotient.K10Forest.forestCert14_ok

-- K10ForestCert15.lean (1 declarations)
#print axioms CarmichaelTotient.K10Forest.forestCert15_ok

-- K10ForestCert16.lean (1 declarations)
#print axioms CarmichaelTotient.K10Forest.forestCert16_ok

-- K10ForestCert17.lean (1 declarations)
#print axioms CarmichaelTotient.K10Forest.forestCert17_ok

-- K10ForestCert18.lean (1 declarations)
#print axioms CarmichaelTotient.K10Forest.forestCert18_ok

-- K10ForestCert19.lean (1 declarations)
#print axioms CarmichaelTotient.K10Forest.forestCert19_ok

-- K10ForestCert20.lean (1 declarations)
#print axioms CarmichaelTotient.K10Forest.forestCert20_ok

-- K10ForestCert21.lean (1 declarations)
#print axioms CarmichaelTotient.K10Forest.forestCert21_ok

-- K10ForestCert22.lean (1 declarations)
#print axioms CarmichaelTotient.K10Forest.forestCert22_ok

-- K10ForestCert23.lean (1 declarations)
#print axioms CarmichaelTotient.K10Forest.forestCert23_ok

-- K10ForestCert24.lean (1 declarations)
#print axioms CarmichaelTotient.K10Forest.forestCert24_ok

-- K10ForestCert25.lean (1 declarations)
#print axioms CarmichaelTotient.K10Forest.forestCert25_ok

-- K10ForestCert26.lean (1 declarations)
#print axioms CarmichaelTotient.K10Forest.forestCert26_ok

-- K10ForestCert27.lean (1 declarations)
#print axioms CarmichaelTotient.K10Forest.forestCert27_ok

-- K10ForestCert28.lean (1 declarations)
#print axioms CarmichaelTotient.K10Forest.forestCert28_ok

-- K10ForestCert29.lean (1 declarations)
#print axioms CarmichaelTotient.K10Forest.forestCert29_ok

-- K10ForestCert30.lean (1 declarations)
#print axioms CarmichaelTotient.K10Forest.forestCert30_ok

-- K10ForestCert31.lean (1 declarations)
#print axioms CarmichaelTotient.K10Forest.forestCert31_ok

-- K10ForestCert32.lean (1 declarations)
#print axioms CarmichaelTotient.K10Forest.forestCert32_ok

-- K10ForestCert33.lean (1 declarations)
#print axioms CarmichaelTotient.K10Forest.forestCert33_ok

-- K10ForestCert34.lean (1 declarations)
#print axioms CarmichaelTotient.K10Forest.forestCert34_ok

-- K10ForestCert35.lean (1 declarations)
#print axioms CarmichaelTotient.K10Forest.forestCert35_ok

-- K10ForestCert36.lean (1 declarations)
#print axioms CarmichaelTotient.K10Forest.forestCert36_ok

-- K10ForestCert37.lean (1 declarations)
#print axioms CarmichaelTotient.K10Forest.forestCert37_ok

-- K10ForestCert38.lean (1 declarations)
#print axioms CarmichaelTotient.K10Forest.forestCert38_ok

-- K10ForestCert39.lean (1 declarations)
#print axioms CarmichaelTotient.K10Forest.forestCert39_ok

-- K10ForestCert40.lean (1 declarations)
#print axioms CarmichaelTotient.K10Forest.forestCert40_ok

-- K10ForestCert41.lean (1 declarations)
#print axioms CarmichaelTotient.K10Forest.forestCert41_ok

-- K10ForestCover.lean (8 declarations)
#print axioms CarmichaelTotient.K10Forest.k10_cover_hMin_ok
#print axioms CarmichaelTotient.K10Forest.k10_cover_vMin_ok
#print axioms CarmichaelTotient.K10Forest.k10_cover_pts_ok
#print axioms CarmichaelTotient.K10Forest.k10_cover_rows_02_17
#print axioms CarmichaelTotient.K10Forest.k10_cover_rows_18_33
#print axioms CarmichaelTotient.K10Forest.k10_cover_rows_34_49
#print axioms CarmichaelTotient.K10Forest.k10_cover_rows_50_65
#print axioms CarmichaelTotient.K10Forest.k10_cover_rows_66_97

-- K10ForestKernel.lean (19 declarations)
#print axioms CarmichaelTotient.K10Forest.twoPow200_eq
#print axioms CarmichaelTotient.K10Forest.tenPow60_eq
#print axioms CarmichaelTotient.K10Forest.BinTree.allWithKeyAux_sound
#print axioms CarmichaelTotient.K10Forest.BinTree.allWithKey_sound
#print axioms CarmichaelTotient.K10Forest.BinTree.Forall.getD
#print axioms CarmichaelTotient.K10Forest.listGet4?_mem
#print axioms CarmichaelTotient.K10Forest.modPowAuxK10_eq
#print axioms CarmichaelTotient.K10Forest.modPowFuelK10_eq
#print axioms CarmichaelTotient.K10Forest.isSmallPrimeBool_sound
#print axioms CarmichaelTotient.K10Forest.checkPrimeCert_sound
#print axioms CarmichaelTotient.K10Forest.checkPrimeBatch_sound
#print axioms CarmichaelTotient.K10Forest.nodup_of_isInc
#print axioms CarmichaelTotient.K10Forest.mem_iff_memNatList
#print axioms CarmichaelTotient.K10Forest.checkK10Tree_sound
#print axioms CarmichaelTotient.K10Forest.initStateOfKind_dominates
#print axioms CarmichaelTotient.K10Forest.checkWitnessKind_sound
#print axioms CarmichaelTotient.K10Forest.coverMap_covers_sound
#print axioms CarmichaelTotient.K10Forest.checkCoverBatch_mem
#print axioms CarmichaelTotient.K10Forest.k10RungCertificate_60_of_coverMap

-- K10ForestMain.lean (2 declarations)
#print axioms CarmichaelTotient.k10RungCertificate_60
#print axioms CarmichaelTotient.k10_divisible_totient_ge_10_pow_60

-- K10ForestPrimeTable.lean (2 declarations)
#print axioms CarmichaelTotient.K10Forest.getK10Prime_zero
#print axioms CarmichaelTotient.K10Forest.getK10Prime_two

-- K10ForestPrimes.lean (2 declarations)
#print axioms CarmichaelTotient.K10Forest.k10Prime_lt_prime
#print axioms CarmichaelTotient.K10Forest.getK10Prime_prime

-- K10ForestPrimes01.lean (8 declarations)
#print axioms CarmichaelTotient.K10Forest.primeCerts01_0_len
#print axioms CarmichaelTotient.K10Forest.primeCerts01_0_ok
#print axioms CarmichaelTotient.K10Forest.primeCerts01_1_len
#print axioms CarmichaelTotient.K10Forest.primeCerts01_1_ok
#print axioms CarmichaelTotient.K10Forest.primeCerts01_2_len
#print axioms CarmichaelTotient.K10Forest.primeCerts01_2_ok
#print axioms CarmichaelTotient.K10Forest.primeCerts01_3_len
#print axioms CarmichaelTotient.K10Forest.primeCerts01_3_ok

-- K10ForestPrimes02.lean (8 declarations)
#print axioms CarmichaelTotient.K10Forest.primeCerts02_0_len
#print axioms CarmichaelTotient.K10Forest.primeCerts02_0_ok
#print axioms CarmichaelTotient.K10Forest.primeCerts02_1_len
#print axioms CarmichaelTotient.K10Forest.primeCerts02_1_ok
#print axioms CarmichaelTotient.K10Forest.primeCerts02_2_len
#print axioms CarmichaelTotient.K10Forest.primeCerts02_2_ok
#print axioms CarmichaelTotient.K10Forest.primeCerts02_3_len
#print axioms CarmichaelTotient.K10Forest.primeCerts02_3_ok

-- K10ForestPrimes03.lean (8 declarations)
#print axioms CarmichaelTotient.K10Forest.primeCerts03_0_len
#print axioms CarmichaelTotient.K10Forest.primeCerts03_0_ok
#print axioms CarmichaelTotient.K10Forest.primeCerts03_1_len
#print axioms CarmichaelTotient.K10Forest.primeCerts03_1_ok
#print axioms CarmichaelTotient.K10Forest.primeCerts03_2_len
#print axioms CarmichaelTotient.K10Forest.primeCerts03_2_ok
#print axioms CarmichaelTotient.K10Forest.primeCerts03_3_len
#print axioms CarmichaelTotient.K10Forest.primeCerts03_3_ok

-- K10ForestPrimes04.lean (8 declarations)
#print axioms CarmichaelTotient.K10Forest.primeCerts04_0_len
#print axioms CarmichaelTotient.K10Forest.primeCerts04_0_ok
#print axioms CarmichaelTotient.K10Forest.primeCerts04_1_len
#print axioms CarmichaelTotient.K10Forest.primeCerts04_1_ok
#print axioms CarmichaelTotient.K10Forest.primeCerts04_2_len
#print axioms CarmichaelTotient.K10Forest.primeCerts04_2_ok
#print axioms CarmichaelTotient.K10Forest.primeCerts04_3_len
#print axioms CarmichaelTotient.K10Forest.primeCerts04_3_ok

-- K10ForestPrimes05.lean (8 declarations)
#print axioms CarmichaelTotient.K10Forest.primeCerts05_0_len
#print axioms CarmichaelTotient.K10Forest.primeCerts05_0_ok
#print axioms CarmichaelTotient.K10Forest.primeCerts05_1_len
#print axioms CarmichaelTotient.K10Forest.primeCerts05_1_ok
#print axioms CarmichaelTotient.K10Forest.primeCerts05_2_len
#print axioms CarmichaelTotient.K10Forest.primeCerts05_2_ok
#print axioms CarmichaelTotient.K10Forest.primeCerts05_3_len
#print axioms CarmichaelTotient.K10Forest.primeCerts05_3_ok

-- K10ForestPrimes06.lean (8 declarations)
#print axioms CarmichaelTotient.K10Forest.primeCerts06_0_len
#print axioms CarmichaelTotient.K10Forest.primeCerts06_0_ok
#print axioms CarmichaelTotient.K10Forest.primeCerts06_1_len
#print axioms CarmichaelTotient.K10Forest.primeCerts06_1_ok
#print axioms CarmichaelTotient.K10Forest.primeCerts06_2_len
#print axioms CarmichaelTotient.K10Forest.primeCerts06_2_ok
#print axioms CarmichaelTotient.K10Forest.primeCerts06_3_len
#print axioms CarmichaelTotient.K10Forest.primeCerts06_3_ok

-- K10ForestPrimes07.lean (8 declarations)
#print axioms CarmichaelTotient.K10Forest.primeCerts07_0_len
#print axioms CarmichaelTotient.K10Forest.primeCerts07_0_ok
#print axioms CarmichaelTotient.K10Forest.primeCerts07_1_len
#print axioms CarmichaelTotient.K10Forest.primeCerts07_1_ok
#print axioms CarmichaelTotient.K10Forest.primeCerts07_2_len
#print axioms CarmichaelTotient.K10Forest.primeCerts07_2_ok
#print axioms CarmichaelTotient.K10Forest.primeCerts07_3_len
#print axioms CarmichaelTotient.K10Forest.primeCerts07_3_ok

-- K10ForestPrimes08.lean (8 declarations)
#print axioms CarmichaelTotient.K10Forest.primeCerts08_0_len
#print axioms CarmichaelTotient.K10Forest.primeCerts08_0_ok
#print axioms CarmichaelTotient.K10Forest.primeCerts08_1_len
#print axioms CarmichaelTotient.K10Forest.primeCerts08_1_ok
#print axioms CarmichaelTotient.K10Forest.primeCerts08_2_len
#print axioms CarmichaelTotient.K10Forest.primeCerts08_2_ok
#print axioms CarmichaelTotient.K10Forest.primeCerts08_3_len
#print axioms CarmichaelTotient.K10Forest.primeCerts08_3_ok

-- K10ForestPrimes09.lean (8 declarations)
#print axioms CarmichaelTotient.K10Forest.primeCerts09_0_len
#print axioms CarmichaelTotient.K10Forest.primeCerts09_0_ok
#print axioms CarmichaelTotient.K10Forest.primeCerts09_1_len
#print axioms CarmichaelTotient.K10Forest.primeCerts09_1_ok
#print axioms CarmichaelTotient.K10Forest.primeCerts09_2_len
#print axioms CarmichaelTotient.K10Forest.primeCerts09_2_ok
#print axioms CarmichaelTotient.K10Forest.primeCerts09_3_len
#print axioms CarmichaelTotient.K10Forest.primeCerts09_3_ok

-- K10ForestPrimes10.lean (8 declarations)
#print axioms CarmichaelTotient.K10Forest.primeCerts10_0_len
#print axioms CarmichaelTotient.K10Forest.primeCerts10_0_ok
#print axioms CarmichaelTotient.K10Forest.primeCerts10_1_len
#print axioms CarmichaelTotient.K10Forest.primeCerts10_1_ok
#print axioms CarmichaelTotient.K10Forest.primeCerts10_2_len
#print axioms CarmichaelTotient.K10Forest.primeCerts10_2_ok
#print axioms CarmichaelTotient.K10Forest.primeCerts10_3_len
#print axioms CarmichaelTotient.K10Forest.primeCerts10_3_ok

-- K10ForestPrimes11.lean (8 declarations)
#print axioms CarmichaelTotient.K10Forest.primeCerts11_0_len
#print axioms CarmichaelTotient.K10Forest.primeCerts11_0_ok
#print axioms CarmichaelTotient.K10Forest.primeCerts11_1_len
#print axioms CarmichaelTotient.K10Forest.primeCerts11_1_ok
#print axioms CarmichaelTotient.K10Forest.primeCerts11_2_len
#print axioms CarmichaelTotient.K10Forest.primeCerts11_2_ok
#print axioms CarmichaelTotient.K10Forest.primeCerts11_3_len
#print axioms CarmichaelTotient.K10Forest.primeCerts11_3_ok

-- K10ForestPrimes12.lean (8 declarations)
#print axioms CarmichaelTotient.K10Forest.primeCerts12_0_len
#print axioms CarmichaelTotient.K10Forest.primeCerts12_0_ok
#print axioms CarmichaelTotient.K10Forest.primeCerts12_1_len
#print axioms CarmichaelTotient.K10Forest.primeCerts12_1_ok
#print axioms CarmichaelTotient.K10Forest.primeCerts12_2_len
#print axioms CarmichaelTotient.K10Forest.primeCerts12_2_ok
#print axioms CarmichaelTotient.K10Forest.primeCerts12_3_len
#print axioms CarmichaelTotient.K10Forest.primeCerts12_3_ok

-- K10ForestPrimes13.lean (8 declarations)
#print axioms CarmichaelTotient.K10Forest.primeCerts13_0_len
#print axioms CarmichaelTotient.K10Forest.primeCerts13_0_ok
#print axioms CarmichaelTotient.K10Forest.primeCerts13_1_len
#print axioms CarmichaelTotient.K10Forest.primeCerts13_1_ok
#print axioms CarmichaelTotient.K10Forest.primeCerts13_2_len
#print axioms CarmichaelTotient.K10Forest.primeCerts13_2_ok
#print axioms CarmichaelTotient.K10Forest.primeCerts13_3_len
#print axioms CarmichaelTotient.K10Forest.primeCerts13_3_ok

-- K10ForestPrimes14.lean (8 declarations)
#print axioms CarmichaelTotient.K10Forest.primeCerts14_0_len
#print axioms CarmichaelTotient.K10Forest.primeCerts14_0_ok
#print axioms CarmichaelTotient.K10Forest.primeCerts14_1_len
#print axioms CarmichaelTotient.K10Forest.primeCerts14_1_ok
#print axioms CarmichaelTotient.K10Forest.primeCerts14_2_len
#print axioms CarmichaelTotient.K10Forest.primeCerts14_2_ok
#print axioms CarmichaelTotient.K10Forest.primeCerts14_3_len
#print axioms CarmichaelTotient.K10Forest.primeCerts14_3_ok

-- K10ForestPrimes15.lean (4 declarations)
#print axioms CarmichaelTotient.K10Forest.primeCerts15_0_len
#print axioms CarmichaelTotient.K10Forest.primeCerts15_0_ok
#print axioms CarmichaelTotient.K10Forest.primeCerts15_1_len
#print axioms CarmichaelTotient.K10Forest.primeCerts15_1_ok

-- ReciprocalSum.lean (35 declarations)
#print axioms CarmichaelTotient.inv_le_ceilDiv_div
#print axioms CarmichaelTotient.sum_inv_le_ceilDiv_sum
#print axioms CarmichaelTotient.finset_ceilSum_eq_listCeilSum
#print axioms CarmichaelTotient.sum_inv_toFinset_lt_of_listCeilSum
#print axioms CarmichaelTotient.sum_inv_le_card_div_min
#print axioms CarmichaelTotient.sum_powersetCard_prod_le_pow
#print axioms CarmichaelTotient.sum_Icc_pow_le_div_one_sub
#print axioms CarmichaelTotient.sum_inv_additional_primes_le
#print axioms CarmichaelTotient.reciprocal_sum_le_of_seed_decomposition
#print axioms CarmichaelTotient.reciprocal_sum_lt_half_of_seed_batch
#print axioms CarmichaelTotient.atanhPoly_le_log_ratio
#print axioms CarmichaelTotient.log_ratio_le_atanhPoly_add
#print axioms CarmichaelTotient.ten_pow_1936274_lt_two_pow_6432163
#print axioms CarmichaelTotient.six_mul_ten_pow_lt_two_pow_of_margin
#print axioms CarmichaelTotient.twelve_mul_ten_pow_lt_two_pow_of_margin
#print axioms CarmichaelTotient.case1_100b_bit_transfer
#print axioms CarmichaelTotient.case2_100b_bit_transfer
#print axioms CarmichaelTotient.hundred_billion_value_and_density_from_seed_batches
#print axioms CarmichaelTotient.evalLadder_eq_evalLadderPrimes
#print axioms CarmichaelTotient.case1_ladder_bits_and_primes
#print axioms CarmichaelTotient.case2_ladder_bits_and_primes
#print axioms CarmichaelTotient.ten_pow_59_lt_two_pow_196
#print axioms CarmichaelTotient.case1_ladder_ceilSum_lt
#print axioms CarmichaelTotient.case2_ladder_ceilSum_lt
#print axioms CarmichaelTotient.case1_ladder_bits_eq
#print axioms CarmichaelTotient.case2_ladder_bits_eq
#print axioms CarmichaelTotient.case1_ladder_reciprocal_sum_lt_half
#print axioms CarmichaelTotient.case2_ladder_reciprocal_sum_lt_half
#print axioms CarmichaelTotient.carmichael_case1_totient_gt_10_pow_10240
#print axioms CarmichaelTotient.carmichael_case2_totient_gt_10_pow_10118
#print axioms CarmichaelTotient.carmichael_in_kernel_value_and_density_10118
#print axioms CarmichaelTotient.carmichael_totient_gt_10_pow_10118
#print axioms CarmichaelTotient.carmichael_totient_gt_10_pow_10117
#print axioms CarmichaelTotient.carmichael_liminf_density_lt_10_pow_neg_5059
#print axioms CarmichaelTotient.carmichael_counterexample_gt_10_pow_10119

-- Seeds100B.lean (12 declarations)
#print axioms CarmichaelTotient.case1Seeds100B_length
#print axioms CarmichaelTotient.case2Seeds100B_length
#print axioms CarmichaelTotient.case1Seeds100B_inc
#print axioms CarmichaelTotient.case2Seeds100B_inc
#print axioms CarmichaelTotient.case1Seeds100B_all_pos
#print axioms CarmichaelTotient.case2Seeds100B_all_pos
#print axioms CarmichaelTotient.case1Seeds100B_ceilSum
#print axioms CarmichaelTotient.case2Seeds100B_ceilSum
#print axioms CarmichaelTotient.case1Seeds100B_last
#print axioms CarmichaelTotient.case2Seeds100B_last
#print axioms CarmichaelTotient.case1Seeds100B_recip_le_third
#print axioms CarmichaelTotient.case2Seeds100B_recip_le_third
