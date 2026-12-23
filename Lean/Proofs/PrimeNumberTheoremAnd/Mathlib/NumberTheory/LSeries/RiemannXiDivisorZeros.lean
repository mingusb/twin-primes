/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PrimeNumberTheoremAnd.Mathlib.Analysis.Complex.DivisorFiber
public import PrimeNumberTheoremAnd.Mathlib.NumberTheory.LSeries.RiemannZetaHadamard

/-!
# Divisor-indexed zeros of Riemann's xi function

This file gives an ASCII-facing name to the nonzero divisor index of riemannXi
and proves that every indexed divisor value is an actual zero. The divisor
index retains analytic multiplicity.
-/

@[expose] public section

noncomputable section

open Complex Set

/-- The nonzero xi divisor, indexed with analytic multiplicity. -/
abbrev RiemannXiDivisorZeroIndex : Type :=
  Complex.Hadamard.divisorZeroIndex₀ riemannXi (Set.univ : Set ℂ)

/-- The complex value carried by a xi divisor index. -/
abbrev riemannXiDivisorZeroValue (p : RiemannXiDivisorZeroIndex) : ℂ :=
  Complex.Hadamard.divisorZeroIndex₀_val p

@[simp]
theorem riemannXiDivisorZeroValue_ne_zero
    (p : RiemannXiDivisorZeroIndex) :
    riemannXiDivisorZeroValue p ≠ 0 :=
  Complex.Hadamard.divisorZeroIndex₀_val_ne_zero p

/-- Every nonzero xi divisor index is supported at an actual zero of xi. -/
theorem riemannXiDivisorZeroValue_eq_zero
    (p : RiemannXiDivisorZeroIndex) :
    riemannXi (riemannXiDivisorZeroValue p) = 0 := by
  have hDivisor :
      MeromorphicOn.divisor riemannXi (Set.univ : Set ℂ)
          (riemannXiDivisorZeroValue p) ≠ 0 :=
    Complex.Hadamard.divisorZeroIndex₀_val_mem_divisor_support p
  have hOrder :
      analyticOrderNatAt riemannXi (riemannXiDivisorZeroValue p) ≠ 0 := by
    intro hOrderZero
    apply hDivisor
    rw [Complex.Hadamard.divisor_univ_eq_analyticOrderNatAt_int
      differentiable_riemannXi]
    simp [hOrderZero]
  exact apply_eq_zero_of_analyticOrderNatAt_ne_zero hOrder

/-- ASCII-facing expansion of the completed zeta factor away from zero. -/
theorem completedRiemannZeta_eq_cpow_mul_Gamma_mul_riemannZeta
    {s : ℂ} (hs0 : s ≠ 0) (hGamma : Gamma (s / 2) ≠ 0) :
    completedRiemannZeta s =
      (Real.pi : ℂ) ^ (-s / 2) * Gamma (s / 2) * riemannZeta s := by
  rw [riemannZeta_def_of_ne_zero hs0, Gammaℝ_def]
  field_simp [hGamma]


