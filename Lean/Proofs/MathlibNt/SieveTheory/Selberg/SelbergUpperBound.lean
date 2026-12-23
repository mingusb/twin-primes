module
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Data.Int.GCD
public import Mathlib.Analysis.SpecialFunctions.Exp
public import MathlibNt.SieveTheory.Arithmetic.MertensTheorem

@[expose] public section


/-!
# MathlibNt.SieveTheory.SelbergUpperBound

## Selberg sieve and the target bound Ω ≤ 3.9404 𝔖(N) N/log²N

The Selberg sieve is a central tool for the upper bound on Ω in Chen's theorem.
Selberg upper-bound weights λ_d lead to a main term M₁ and a remainder R.

**Classical proof outline** (Liu 2022, §III):

1. **Selberg weights** (Lemma 3): construct λ_d with
   - λ₁ = 1 and λ_d = 0 for d > z or d ∤ Q;
   - |λ_d| ≤ 1;
   - Σ_{d₁,d₂} λ_{d₁}λ_{d₂}/φ([d₁,d₂]) = [8 + O(ε)] 𝔖(N)/log N.

2. **Numerical integration** (Lemma 4):
   Σ_a f(a)/(a log(N/a)) ≤ 0.49254/log N.

3. **Main term**: for suitably controlled ε,
   M₁ ≤ [8 + O(ε)] · 0.49254 · 𝔖(N) N/log²N ≤ 3.94033 𝔖(N) N/log²N.

4. **Remainder**: R ≪ N/log^A N, using Pan's mean-value theorem.

5. **Combination**: Ω ≤ M₁ + |R| ≤ 3.9404 𝔖(N) N/log²N.

This module connects the development to `Mathlib.NumberTheory.SelbergSieve`
and proves finite algebraic and divisor-sum results. The interfaces for the
numerical main and error terms below allow constants depending on a fixed N;
they do not establish the uniform optimized bounds in this classical outline.

References:
  - Selberg, A. (1947), Norske Vid. Selsk. Forh. Trondheim 19, 75-79
  - Liu, Z. (2022), arXiv:2203.07871, Lemma 3-4, §III
  - Halberstam & Richert, "Sieve Methods" (1974), Ch. 3
  - Mathlib `SelbergSieve.lean`: BoundingSieve, SelbergSieve, Λ² sieve
-/

namespace MathlibNt.SieveTheory.SelbergUpperBound

open Real Finset
open MathlibNt.SieveTheory.MertensTheorem

open scoped Classical
open scoped ArithmeticFunction.Moebius
open scoped ArithmeticFunction.zeta

/-! ## 1. Selberg sieve weights (Lemma 3) -/


/-! ## 2. Numerical integration (Lemma 4) -/


/-! ## 3. Estimating the main term M₁ -/


/-! ## 4. Estimating the remainder R -/


/-! ## 5. Combined upper-bound interfaces for Ω -/


/-! ## 6. Correspondence with Mathlib's Selberg sieve -/

/-
`Mathlib.NumberTheory.SelbergSieve` provides:
  - `BoundingSieve`: the general sieve setup;
  - `SelbergSieve`: a structure adding a level parameter;
  - `IsUpperMoebius`: the upper Möbius condition;
  - `siftedSum_le_mainSum_errSum_of_upperMoebius`: the basic upper-sieve theorem;
  - `lambdaSquared`: Λ² sieve weights;
  - `upperMoebius_lambdaSquared`: the upper Möbius property of the Λ² sieve;
  - `mainSum_lambdaSquared_eq_sum_mul_sum_sq`: diagonalization of the main term;
  - `selbergTerms`: the Selberg terms g(d) = ν(d) Π_{p|d} (1-ν(p))⁻¹.

This section connects these Mathlib objects to `SelbergWeights`.
-/

open BoundingSieve


/-! ## 7. Auxiliary definition: π(x; a, q, l) -/


/-! ## 6.5a. Ingredients for `divisor_sum_bound` -/





/-! ## 6.5. Lemma 2 (divisor-sum bound) -/








/-! ## 6.6. Liu's correction: the case (a,d)>1 (Section IV) -/


/-! ## 8. Mathematical scope -/

/-
**Selberg upper-sieve definitions and bounds**:

1. **Definitions**:
   - `SelbergWeights`: normalization, support, and size conditions on λ_d
   - `selbergQ`: the product of primes below the cutoff that do not divide N
   - `selbergLambdaSquared`: a bridge to Mathlib's `lambdaSquared`
   - `primesInAP_weighted`: a local progression count requiring ap to be prime
   - `weightedDistributionError`: the weighted distribution error

2. **Fixed-parameter interfaces and finite algebraic results**:
   - `selberg_sieve_weights_exist` (Lemma 3 interface): weights with a pointwise remainder
   - `lemma4_numerical_bound`: a fixed-parameter remainder, not the classical integral bound
   - `integral_margin`: `0.49253 < 0.49254`, not a formalization of the integral estimate
   - `logarithmicIntegral_approx`: the local approximation term is x/log x by definition
   - `coefficient_product`: 8 × 0.49254 = 3.94032
   - `lcm_pair_count`: the combinatorial interpretation of 3^ω(d) for squarefree d
   - `divisor_sum_bound` and `divisor_sum_bound_mu2`: uniform divisor-sum bounds

3. **Pointwise bounds, distinct from classical uniform conclusions**:
   - `main_term_bound`: M₁ ≤ 3.94033 𝔖(N) N/log²N plus a pointwise remainder
   - `error_term_bound`: a fixed-parameter remainder on the N/log^A N scale,
     not Pan's mean-value theorem
   - `chenOmega_complete_bound`: Ω ≤ 3.9404 𝔖(N) N/log²N plus a remainder
   - `chenOmega_simple_bound`: the same pointwise shape without ε
   - `coprime_condition_implies_bounded_ap`: (a,d)>1 implies π ≤ 1 for the local count

4. **Mathlib correspondences**:
   - `selberg_lambda_is_upper_moebius`: Selberg weights give `IsUpperMoebius`
   - `omega_upper_bound_via_mathlib`: `siftedSum_le_mainSum_errSum_of_upperMoebius`
   - `mainSum_diag_via_mathlib`: `mainSum_lambdaSquared_eq_sum_mul_sum_sq`
   - `mainSum_cauchy_schwarz_lower_bound`: the finite Cauchy-Schwarz lower bound

5. **Requirements for the classical uniform bounds**:
   - Lemma 3 requires optimized Selberg weights and analytic estimates,
     beyond the Mathlib Λ²-sieve diagonalization and the bridges here.
   - Lemma 4 requires Mertens' theorem, partial summation, and the integral bound.
   - The error estimate requires Pan's mean-value theorem
     (see `BombieriVinogradov.lean`) and control of the noncoprime contribution.

6. **Numerical constants**:
   - 8 × 0.49254 = 3.94032 < 3.94033 (main-term coefficient with a margin)
   - 0.49254 (the integral upper bound in Chen 1973, equation (28))
   - 3.9404 = 3.94033 + 0.00007 (including the error margin)
-/

end MathlibNt.SieveTheory.SelbergUpperBound
