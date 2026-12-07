# Carmichael's Totient Conjecture: Kernel-Verified 10^10,119 Lower Bound, 10^-5,059 Density Bound, 10^60 k = 10 Descent, and Structural Theory

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24490744.svg)](https://doi.org/10.5281/zenodo.24490744)

Pure-kernel Lean 4 (`v4.35.0`) + Mathlib formalization covering **8 of 10 proved preprint claims (80%)** with **zero written-only theorems or analytic gaps** (`130` compared theorems in `Challenge.lean` / `Solution.lean` checked by Palomar Comparator; separately, `CarmichaelTotient/VerifyDraft5.lean` runs `#print axioms` on the `413` declarations explicitly listed in that script across the `78` source files — zero `sorry`, zero `native_decide`, standard axioms `propext`, `Quot.sound`, and `Classical.choice` only).

- **Companion preprint, interactive Lean 4 Proof Blueprint, and verification archive:** https://mathdiscoveries.org/results/carmichael-totient
- **Author:** Tyler B. Hughes (AI-assisted mathematical research and formalization; unrefereed)

## Highlights

- **Unconditional kernel lower bounds (`carmichael_counterexample_gt_10_pow_10119`, `carmichael_case1_gt_10_pow_10240`, `carmichael_totient_gt_10_pow_10118`):** Every counterexample `x` to Carmichael's totient conjecture satisfies **`x > 10^10,119`** and **`φ(x) > 10^10,118`** (`x, φ(x) > 10^10,240` when `27 ∤ x`; `x > 10^10,119` and `φ(x) > 10^10,118` when `27 ∣ x`) via two certified Lucas primality ladders totaling `161` prime entries (`159` distinct primes across cases) and `10^59 < 2^196`.
- **Unconditional pure-kernel limiting singleton density (`carmichael_in_kernel_value_and_density_10118`, `carmichael_liminf_density_lt_10_pow_neg_5059`):** Proves **`liminf V₁(X)/V(X) < 10^(-5,059)`** purely inside Lean 4 via reciprocal-sum transfer, Ford's Lemmas 7.4–7.5 (`ford_lemma_7_4_7_5`), and Chebyshev's prime lower bound.
- **Pure-kernel Ford `k = 10` divisible-preimage descent (`k10_divisible_totient_ge_10_pow_60`, `k10RungCertificate_60`):** Any totient `m` whose positive preimages are all divisible by `10` satisfies **`m ≥ 10^60`**, proved purely inside the Lean 4 kernel across all `8,243` admissible roots using `1,327` compressed descent trees (`54` horizontal rays, `104` vertical rays, `1,169` point roots) and `3,154` Lucas-certified primes (alongside the Round-1 bound `k10_witness_ge_32000`).
- **Zero-written-gap external certificate transfer (`carmichael_bound_strict_from_certificate`, `hundred_billion_value_and_density_from_seed_batches`, `six_mul_ten_pow_lt_two_pow_of_margin`, `twelve_mul_ten_pow_lt_two_pow_of_margin`):** Formalizes the certificate soundness, reciprocal-sum, and rational bit-to-decimal transfer theorems bridging the external `1.965`-billion-prime Lucas certificate (`x, φ(x) > 10^100,000,160,994` and `liminf V₁(X)/V(X) < 10^(-50,000,080,497)`). The compared transfer theorem `hundred_billion_value_and_density_from_seed_batches` takes both seed-set reciprocal-sum bounds (`≤ 1/3`) as explicit hypotheses alongside the external forced-prime sets, product bit bounds, and batch decompositions; the concrete `2,000`-seed ceiling-sum proofs (`case1Seeds100B_recip_le_third`, `case2Seeds100B_recip_le_third`) live in `CarmichaelTotient/Seeds100B.lean` outside the `130` Comparator-selected declarations.
- **Classical structural theory & grounding witnesses:** Ford's Lemma 7.2 (`ford_lemma_7_2`), Klee's (1947) minimal-counterexample structure (`minimal_counterexample_structure`), Pomerance's (1974) sufficient condition (`pomerance_sufficient_condition`), the algebraic prime-shift fiber bijection and counterexample-multiplication steps of Erdős (1958, *Acta Arith.* 4, 10–19, Theorem 4: `erdos_mul_prime_counterexample_iff`, `erdos_1958_totient_fiber_eq`, `erdos_1958_counterexample_step`) together with the conditional infinitude implication (`erdos_1958_infinitude_from_sieve`, taking Erdős's unformalized Brun-sieve multiplier supply as the explicit hypothesis `hsieve`), Ford's `k = 6` reduction (`no_k6_witness_implies_carmichael`), and concrete non-vacuity witnesses (`totient_eq_ten_iff`, `k11_witness_110`).

## Build & Verify

```sh
lake build Challenge Solution
```

Carmichael's totient conjecture remains open. No human mathematician has yet refereed the proof.

## Prior Work and Antecedents

- **Robert D. Carmichael**, *"Note on Euler's phi-function"* (`https://doi.org/10.1090/S0002-9904-1922-03504-5`) — Poses Carmichael's totient conjecture and proves x > 10^37.
- **Victor L. Klee Jr.**, *"On a conjecture of Carmichael"* (`https://doi.org/10.1090/S0002-9904-1947-08940-0`) — Proves minimal counterexample structure (4 || x and Fermat prime exclusions) and x > 10^400.
- **Paul Erdős**, *"Some remarks on Euler's phi function"* (`https://doi.org/10.4064/aa-4-1-10-19`, *Acta Arith.* 4 (1958), 10–19) — Theorem 4 introduces the prime-shift fiber bijection preserving totient multiplicity; this repository formalizes the algebraic fiber bijection (`erdos_1958_totient_fiber_eq`), multiplication criterion (`erdos_mul_prime_counterexample_iff`), counterexample step (`erdos_1958_counterexample_step`), and conditional infinitude implication (`erdos_1958_infinitude_from_sieve`), while Erdős's analytic Brun-sieve proof of multiplier existence is supplied as the explicit hypothesis `hsieve` rather than formalized in Lean.
- **Carl Pomerance**, *"On Carmichael's conjecture"* (`https://doi.org/10.1090/S0002-9939-1974-0340161-0`) — Establishes Pomerance's sufficient condition for a Carmichael counterexample.
- **Pierre Masai and Alain Valette**, *"A lower bound for a counterexample to Carmichael's conjecture"* (`https://zbmath.org/0484.10004`) — Establishes x > 10^10,000; this formalization proves x > 10^10,119 and m > 10^10,118 purely inside the Lean 4 kernel.
- **Kevin Ford**, *"The distribution of totients"* (`https://doi.org/10.1023/A:1009761909132`) — Formulates Lemma 7.2, Lemmas 7.4-7.5, the k = 6 reduction, and the divisible-preimage problem in Section 7.3.
