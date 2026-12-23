module
public import MathlibNt.SieveTheory.Selberg.TruncatedOptimalWeights
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.NumberTheory.ArithmeticFunction.Zeta
public import Mathlib.NumberTheory.Divisors

public import AnalyticNumberTheory.Sieve.LinearSieve
public import AnalyticNumberTheory.Sieve.SelbergIdentities
public import AnalyticNumberTheory.Sieve.WeightedPan

@[expose] public section


/-! # AnalyticNumberTheory.Sieve.SelbergUpperBound

## Generic Selberg upper-bound sieve

The Selberg sieve is a central tool for the upper bound on `Ω` in
Chen's theorem. An upper Moebius sequence from Λ² weights separates
the sifted count into a main term and a remainder. The classical
shape (Halberstam--Richert 1974 Ch. 3; Nathanson GTM 164 Ch. 10;
Liu 2022 §III) is
`S(A,P,z) ≤ X/G(z) + Σ |R_d|`, where
`G(z) = Σ_{d|P} g(d)` and
`g(d) = ν(d)·∏_{p|d}(1−ν(p))⁻¹`.
For the full divisor sum used here, optimal Λ² weights attain
`mainSum = 1/G(z)`.

This module supplies:

1. `SelbergWeights`, a generic bounded, supported weight structure,
   and its trivial existence theorem `selberg_sieve_weights_exist`.
2. Bridges to mathlib's `BoundingSieve.lambdaSquared`:
   `selberg_lambda_is_upper_moebius`, the basic upper bound
   `omega_upper_bound_via_mathlib`, diagonalization
   `mainSum_diag_via_mathlib`, and the Cauchy--Schwarz lower bound
   `mainSum_cauchy_schwarz_lower_bound`.
3. Explicit optimal full-divisor weights `optimalSelbergWeight`,
   with `mainSum(Λ²w*) = (Σg)⁻¹` (`optimalSelbergMainSum_eq`),
   giving the finite theorem `selberg_upper_bound_optimal`
   without additional analytic input.
4. `UniformSelbergUpperBound` for a family of `BoundingSieve`
   structures, with `N₀` before `∀ N`, proved directly from
   the optimal-weight theorem. The numerical Chen bound
   `3.9404·𝔖(N)·N/log²N` additionally requires Mertens/singular-series
   main-term estimates and a weighted Pan remainder input
   (`WeightedPan`); the finite theorem does not supply them.

References:
  - Selberg, A. (1947), Norske Vid. Selsk. Forh. Trondheim 19, 75-79
  - Halberstam & Richert, "Sieve Methods" (1974), Ch. 3
  - Nathanson, "Additive Number Theory: The Classical Bases" (1996), Ch. 10
  - Liu, Z. (2022), arXiv:2203.07871, §III
  - Mathlib `SelbergSieve.lean`: BoundingSieve, Λ² sieve, selbergTerms
-/

namespace AnalyticNumberTheory.Sieve

open MathlibNt.SieveTheory.LiuWeight

open Finset Real

open scoped Classical
open scoped ArithmeticFunction.Moebius
open scoped ArithmeticFunction.zeta

/-! ## 1. Selberg weight structure -/


/-! ## 2. Bridges to mathlib -/





/-! ## 3. Optimal Selberg weights -/













/-! ## 3.7 Moebius weights attain the full-divisor optimum -/


/-! ## 4. Uniform finite Selberg upper bound -/


/-! ## 5. Numerical coefficient in Chen's theorem -/


end AnalyticNumberTheory.Sieve
