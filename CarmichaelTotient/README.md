# `CarmichaelTotient`: Formalization of Ford's Lemma 7.2, Pomerance–Klee–Erdős Structural Theory, Valuation Descent Trees (`K = 50/60`), Unconditional `10^10,000 < x` Kernel Bound, and `ct-bound-3` Soundness

Lean 4 (`v4.35.0` + Mathlib `v4.35.0`) formalization for `carmichael-totient-lower-bound` (*Carmichael's Totient Conjecture Counterexample > 10^100,000,160,994*).

## File Layout

- `lean/CarmichaelTotient.lean` — Root library file re-exporting all 78 audited modules (including `ReciprocalSum`, `Seeds100B`, and `K10ForestMain`).
- `lean/CarmichaelTotient/Lemma72.lean` — Core definitions (`IsCarmichaelCounterexample`, `rad`), Fact 1 (`φ(n)` even for `n ≥ 3`), Fact 2 (`φ(2n) = φ(n)` for odd `n`), Corollary (`4 ∣ x`), Step 0 (`totient_div_of_dvd_div_rad`), Step 1 (`prime_dvd_of_ford_7_2`), Step 2 (`prime_sq_dvd_of_ford_7_2`), and full Ford Lemma 7.2 (`ford_lemma_7_2`).
- `lean/CarmichaelTotient/CaseRules.lean` — First forced squares (`9 ∣ x`, `49 ∣ x`, `43^2 ∣ x`), closure of the `d = 1` chain (`1807 = 13 * 139`, exact 4 prime-producing divisors of `1806`), exact Case I / Case II split (`carmichael_case_split`), Case I/II step rules (`step_6k_plus_1`, `step_case1_12k_plus_1`, `step_case2_18k_plus_1`), inductive closures (`ForcedCase1`, `ForcedCase2`), square-product divisibility (`base_mul_prod_sq_dvd`), exact bit-sum to base-10 digit lower-bound soundness (`digit_bound_of_bit_sum`, `digit_bound_strict_of_bit_sum`), multi-witness Lucas primality test (`prime_of_lucas_witnesses`, Ford Lemma 7.3), and the parameterized `CarmichaelBoundCertificate` bridge (`carmichael_bound_from_certificate`, `carmichael_bound_strict_from_certificate`).
- `lean/CarmichaelTotient/Carmichael1922.lean` — Verified binary modular exponentiation (`modPowFuel`), Pratt/Lucas primality proofs for all 10 Carmichael (1922) primes (`13, 79, 547, 3319, 1854763` in Case I; `19, 127, 2287, 101347, 304039` in Case II), exact 38-digit and 42-digit divisibility bounds, the unconditional Carmichael (1922) bound `10 ^ 37 ≤ x` (`< x`), and a concrete `CarmichaelBoundCertificate` witness (`carmichael1922Certificate`, `digits = 37`).
- `lean/CarmichaelTotient/StructuralAndPomerance.lean` — Exact `p`-adic valuation of `φ(n)` (`totient_factorization_eq`), Pomerance's (1974) sufficient condition (`pomerance_sufficient_condition`), Klee's (1947) reduced & minimal counterexample structural theorems (`4 ∣ x ∧ ¬ 8 ∣ x` via `exact_four_dvd_of_reduced`, Fermat-prime exclusion `not_fermat_prime_dvd_of_reduced` excluding `5, 17, 257, 65537`), and Erdős's (1958) valence-preserving fiber bijection (`erdos_1958_totient_fiber_eq`, concrete witness `totient_eq_ten_iff`) & counterexample multiplication step (`erdos_1958_counterexample_step`), plus the conditional infinitude implication `erdos_1958_infinitude_from_sieve`, which takes Erdős's unformalized Brun-sieve multiplier supply as the explicit hypothesis `hsieve`, and the conditional exclusion `pomerance_conjecture_excludes_pomerance_numbers`, which takes Pomerance's open conjecture as the explicit hypothesis `hconj`.
- `lean/CarmichaelTotient/ValuationTree.lean` — Part I: Exact prime-power divisibility (`ExactPowDvd`), multi-prime product split (`ford_product_split_counterexample`), general multi-branch valuation tree (`CarmichaelValuationTree`, `carmichaelValuationTree_sound`), and Klee's 3-way `54k + 1` case split (`step_case2b_54k_plus_1`, `klee_three_way_case_split`). Part II: Ford's (1998, §7.3) divisible-preimage problem (`IsDivisibleTotientWitness`), reduction of Carmichael's Conjecture to `k = 6` (`no_k6_witness_implies_carmichael`), concrete witnesses for `k ∈ {3, 9, 11}` (`m = 54, 110`), `k = 10` Lemmas A, B, B2 (with the `F17-A` guard), and C, unconditional bound `32000 ≤ m` (`k10_witness_ge_32000`), and the `K10DescentTree` / `K10RungCertificate` soundness & root-completeness bridge (`k10_bound_from_rung_certificate`, witnessed unconditionally at `K = 4` by `k10RungCertificate_4`).
- `lean/CarmichaelTotient/TreeAndKleeBounds.lean` — Pure-`Bool` sliding-window bitmask Lucas ladder verifier (`evalLadder`, `checkPrefixSuffix`, `splitChunks`, `checkCaseLadder`) sound with respect to `Case1Certificate` / `Case2Certificate`, 161 kernel-certified primes (81 in Case I -> 10,240 digits; 80 in Case II -> 10,117 digits) instantiating `masaiValette1982Certificate`, and unconditional pure-kernel proofs of `10 ^ 10117 < x`, `10 ^ 10000 < x` (surpassing Masai & Valette 1982), `10 ^ 1000 < x`, and `10 ^ 400 < x` (surpassing Klee 1947).
- `lean/CarmichaelTotient/Verify.lean` — Unified axiom audit (`#print axioms`) of the 413 declarations explicitly listed in `Verify.lean` (identical to `VerifyDraft5.lean`) across all 78 files of `CarmichaelTotient.MaxLean`, generating the shipped `receipt.json` and `axioms.out`.
- `lean/CarmichaelTotient/receipt.json` — Fail-closed kernel verification receipt.

## Theorem-to-Lean Mapping

### Unconditional Theorems (100% Proved in the Lean 4 Kernel, Zero `native_decide`)

| English statement | Lean declaration | Module |
|---|---|---|
| Counterexample definition: `x > 0` and `∀ y, φ(y) = φ(x) → y = x` | `CarmichaelTotient.IsCarmichaelCounterexample` | `Lemma72.lean` |
| Fact 1 & Fact 2 (`φ(n)` even for `n ≥ 3`; `φ(2n) = φ(n)` for odd `n`; `4 ∣ x`) | `totient_even_of_ge_three`, `totient_two_mul_odd`, `four_dvd_counterexample` | `Lemma72.lean` |
| Full Ford Lemma 7.2 (for a counterexample `x`, a unitary divisor `d` of `x` (`d ∣ x`, `gcd(d, x/d) = 1`) with `rad(φ(d)) ∣ x`, and `e ∣ (x/d)/rad(x/d)`: if `P = 1 + e φ(d)` is prime, then `P^2 ∣ x`) | `CarmichaelTotient.ford_lemma_7_2` | `Lemma72.lean` |
| First forced squares (`9 ∣ x`, `49 ∣ x`, `43^2 ∣ x`) & closure of `d = 1` chain | `nine_dvd_counterexample`, `fortynine_dvd_counterexample`, `fortythree_sq_dvd_counterexample`, `d_one_chain_closed` | `CaseRules.lean` |
| Exact Case I / Case II split & step rules `6k+1`, `12k+1`, `18k+1` | `carmichael_case_split`, `step_6k_plus_1`, `step_case1_12k_plus_1`, `step_case2_18k_plus_1` | `CaseRules.lean` |
| Bit-sum to base-10 digit bound soundness & multi-witness Lucas test (Ford Lemma 7.3) | `digit_bound_of_bit_sum`, `digit_bound_strict_of_bit_sum`, `prime_of_lucas_witnesses` | `CaseRules.lean` |
| Unconditional Carmichael (1922) bound `10 ^ 37 < x` (Case II `10 ^ 41 ≤ x`) | `carmichael_counterexample_gt_10_pow_37`, `carmichael_case2_ge_10_pow_41` | `Carmichael1922.lean` |
| Exact `p`-adic valuation of `φ(n)` & prime-divisor characterization | `totient_factorization_eq`, `prime_dvd_totient_iff` | `StructuralAndPomerance.lean` |
| Pomerance's (1974) sufficient condition: `(∀ p, p.Prime → (p-1) ∣ φ(x) → p^2 ∣ x) → A(φ(x)) = 1` | `pomerance_sufficient_condition` | `StructuralAndPomerance.lean` |
| Klee's (1947) reduced/minimal counterexample structure (`4 ∣ x ∧ ¬ 8 ∣ x`; no prime `2^m + 1 > 3` divides `x`) | `exact_four_dvd_of_reduced`, `not_fermat_prime_dvd_of_reduced`, `minimal_counterexample_structure` | `StructuralAndPomerance.lean` |
| Erdős's (1958) valence-preserving fiber bijection & counterexample multiplication step | `erdos_1958_totient_fiber_eq`, `erdos_1958_counterexample_step` | `StructuralAndPomerance.lean` |
| Multi-branch valuation tree soundness & Klee's 3-way `54k + 1` case split | `ford_product_split_counterexample`, `carmichaelValuationTree_sound`, `step_case2b_54k_plus_1`, `klee_three_way_case_split` | `ValuationTree.lean` |
| Ford §7.3 `k = 6` reduction & witnesses `m = 54` (`k ∈ {3, 9}`), `m = 110` (`k = 11`) | `no_k6_witness_implies_carmichael`, `k3_witness_54`, `k9_witness_54`, `k11_witness_110` | `ValuationTree.lean` |
| `k = 10` Lemmas A, B, B2 (`F17-A` guard), C & unconditional bound `32000 ≤ m` | `k10_lemma_A`, `k10_lemma_B`, `k10_lemma_B2`, `k10_lemma_C_five`, `k10_lemma_C_two`, `k10_witness_ge_32000` | `ValuationTree.lean` |
| Unconditional pure-kernel bounds `10 ^ 400 < x` (Klee 1947), `10 ^ 1000 < x`, `10 ^ 10000 < x` (Masai & Valette 1982), and `10 ^ 10117 < x` (Case I `10 ^ 10240 < x`) | `carmichael_counterexample_gt_10_pow_400`, `carmichael_counterexample_gt_10_pow_1000`, `carmichael_counterexample_gt_10_pow_10000`, `carmichael_counterexample_gt_10_pow_10117` | `TreeAndKleeBounds.lean` |

### Conditional Theorems

| English statement | Lean declaration | Module |
|---|---|---|
| Pomerance numbers are excluded under Pomerance's open conjecture: assuming the explicit hypothesis `hconj` (Pomerance's open conjecture: every nonempty finite set `S` of primes has a prime `p ∉ S` with `(p-1) ∣ ∏_{q ∈ S} q(q-1)`, not proved), no `x > 0` satisfies `∀ p, p.Prime → (p-1) ∣ φ(x) → p^2 ∣ x` | `pomerance_conjecture_excludes_pomerance_numbers` | `StructuralAndPomerance.lean` |
| Infinitude implication of Erdős (1958): one counterexample implies infinitely many, assuming the explicit hypothesis `hsieve` (Erdős's Brun-sieve supply of prime-shift multipliers `(k, q)`, not formalized in Lean) | `erdos_1958_infinitude_from_sieve` | `StructuralAndPomerance.lean` |

### Parameterized Certificate Bridges (`ct-bound-3` and `K = 50/60` `k = 10` Descent)

| English statement | Lean declaration | Module |
|---|---|---|
| Paired Case I / Case II certificate interface & soundness (`10 ^ cert.digits < x`) | `CarmichaelBoundCertificate`, `carmichael_bound_from_certificate`, `carmichael_bound_strict_from_certificate` | `CaseRules.lean` |
| Kernel-verified instantiations (`digits = 37` and `digits ≥ 10117`) | `carmichael1922Certificate`, `masaiValette1982Certificate`, `masaiValette1982Certificate_digits_ge` | `Carmichael1922.lean`, `TreeAndKleeBounds.lean` |
| `k = 10` multi-branch descent tree & rung certificate soundness (`10 ^ K ≤ m`) covering the `K = 50` (5,681 roots) and `K = 60` (8,243 roots) rungs, plus unconditional `K = 4` kernel witness | `K10DescentTree`, `K10RungCertificate`, `k10_bound_from_rung_certificate`, `k10RungCertificate_4` | `ValuationTree.lean` |

## Trust Boundary

- **Axioms**: Each of the 413 declarations explicitly listed in `Verify.lean` across all 78 library files (results in `axioms.out`) depends only on Lean 4's three standard logical axioms (`propext`, `Classical.choice`, `Quot.sound`). Zero `sorry`, zero `admit`, zero custom axioms, zero `native_decide` (`Lean.ofReduceBool` and `Lean.trustCompiler` are completely absent).
- **Unconditional scope**: Ford's Lemma 7.2 & Lemma 7.3, Pomerance's (1974) sufficient condition, Klee's (1947) reduced/minimal counterexample theorems (`4 ∥ x`, Fermat-prime exclusion, and 3-way `54k+1` branching), Erdős's (1958) valence-preserving fiber bijection and counterexample multiplication step, general multi-branch valuation trees, Ford's `k = 10` Lemmas A/B/B2/C and `32000 ≤ m`, and the **161-prime `10 ^ 10,117 < x` lower bound** (surpassing both Klee 1947 `10^400` and Masai & Valette 1982 `10^10,000`) are proved **100% unconditionally** inside the Lean 4 kernel.
- **Explicit boundary for the `10^100,000,160,994` (`ct-bound-3`) certificate and `K = 60` (`m ≥ 10^60`) descent**: The 1.965-billion-prime external prime certificate is *not* replayed inside the Lean 4 kernel (see the companion archive at `https://mathdiscoveries.org/results/carmichael-totient`). Instead, `carmichael_bound_strict_from_certificate`, `hundred_billion_value_and_density_from_seed_batches`, and `k10_bound_from_rung_certificate` formalize the exact mathematical soundness and root-enumeration completeness of every verification rule (with `k10RungCertificate_60` and `10 ^ 10,119 < x` proved unconditionally inside the kernel, alongside `masaiValette1982Certificate` and `k10RungCertificate_4`).
