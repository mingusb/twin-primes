/-
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math
-/
module

public import Submission.PrimeGapsTheory.Arithmetic.EulerProducts

import Submission.PrimeGapsTheory.ArithmeticFunction.Estimates
import Submission.PrimeGapsTheory.Tactic.PaperTag

/-!
# The constants A and B

Euler-product descriptions and estimates for the arithmetic constants `A` and `B`.

## Main definitions

* `ASummand`: The summand defining `A`.
* `A`: The arithmetic constant `A` as an infinite sum.
* `TInner`: The inner sum `∑_{v ≤ R/d, (v, dW) = 1} μ(v)² / v`.

## Main results

* `A_eq_eulerProduct`: An Euler-product formula for `A`.
* `A_closed_form`: `A M = (1 / zetaTwo) / ∏ p ∈ M.primeFactors, (1 - 1 / p ^ 2)` for `0 < M`.
* `one_div_totient_eq_one_div_mul_sum_moebius_sq_div_totient`: The divisor-sum formula
  `1/φ(u) = (1/u) ∑_{d ∣ u} μ(d)²/φ(d)`.
* `sum_moebius_sq_div_totient_eq_sum_mul_TInner`: The outer decomposition of
  `∑_{u ≤ R, (u, W) = 1} μ(u)²/φ(u)` along the inner sums `TInner`.
-/

@[expose] public section

open scoped ArithmeticFunction.Moebius

namespace PrimeGaps

open ArithmeticFunction Finset

/-- The `e`-th summand of `A(M)`. -/
noncomputable def ASummand (M : ℕ) (e : ℕ) : ℝ :=
  if Nat.Coprime e M then (μ e : ℝ) / (e : ℝ) ^ 2 else 0

/-- `A(M)` as a `tsum`. -/
@[pg_tag "bg246" "def_AM"]
noncomputable def A (M : ℕ) : ℝ := ∑' e : ℕ, ASummand M e

/-- The arithmetic-function form of the summand. -/
noncomputable def fM (M : ℕ) : ArithmeticFunction ℝ where
  toFun := ASummand M
  map_zero' := by simp [ASummand]

/-- `fM M e = ASummand M e`. -/
lemma fM_apply (M e : ℕ) : fM M e = ASummand M e := rfl


/-- `|fM M e| ≤ 1 / e^2`. -/
lemma abs_fM_le (M e : ℕ) : |fM M e| ≤ 1 / (e : ℝ) ^ 2 := by
  rw [fM_apply, ASummand]
  by_cases h : Nat.Coprime e M
  · rw [if_pos h, abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (e : ℝ) ^ 2)]
    gcongr
    exact mod_cast abs_moebius_le_one (n := e)
  · rw [if_neg h, abs_zero]
    positivity

/-- Absolute summability of `fM M`, by comparison with `∑ 1 / e ^ 2`. -/
lemma summable_norm_fM (M : ℕ) : Summable (fun e ↦ ‖fM M e‖) :=
  Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun e ↦ (Real.norm_eq_abs _).trans_le (abs_fM_le M e)) summable_zetaTwo


/-- The series defining `A M` converges absolutely. -/
@[pg_tag "bg246" "lem_AM_converges"]
theorem A_summable (M : ℕ) : Summable (fun e : ℕ ↦ |ASummand M e|) := by
  simpa [Real.norm_eq_abs, fM_apply] using summable_norm_fM M










end PrimeGaps
