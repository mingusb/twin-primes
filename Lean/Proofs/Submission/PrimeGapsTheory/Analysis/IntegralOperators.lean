/-
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math
-/
module

public import Mathlib.MeasureTheory.Function.L2Space
public import Submission.PrimeGapsTheory.Analysis.Simplex
public import Submission.PrimeGapsTheory.Analysis.Tonelli.LpEuclidean

import Submission.PrimeGapsTheory.Tactic.PaperTag

/-!
# The variational constants `M_k` and `M_{k, ε}`

This file builds the continuous bilinear and quadratic forms obtained by integrating an `L²`
function on a simplex along one coordinate and pairing the resulting marginals, and defines the
variational constants `M_k` and `M_{k, ε}` as suprema of their normalized sums.

## Main definitions

* `EuclideanSpace.tonelliBilinCLM`: the bilinear form `(f, g) ↦ ⟪∫ f dxₘ, ∫ g dxₘ⟫` on `L²(S)`.
* `PrimeGaps.J` and `PrimeGaps.JEps`: the quadratic marginals on the standard simplex `𝓡 k` and
  on the enlarged simplex `𝓡(k, 1 + ε)`.
* `PrimeGaps.M` and `PrimeGaps.MEps`: the associated variational constants.
* `PrimeGaps.r`: the lower bound `r_k = ⌈θ * M_k / 2⌉` on the number of primes targeted.

## Implementation notes

`def_M_k` takes its supremum over `L²(𝓡 k)` directly; `PrimeGaps.M` below realizes it.
-/

@[expose] public section

add_to_pg "maynard" "lem_Ik_L2_continuous" continuous_norm

open ENNReal MeasureTheory Measure EuclideanSpace Finset

local notation "ES(" 𝕜:65 ", " k:65 ")" => EuclideanSpace 𝕜 (Fin k)

-- belongs to mathlib

/-- The continuous bilinear form `(f, g) ↦ ⟪∫ f dxₘ, ∫ g dxₘ⟫` on `L²(S)`, obtained by
integrating along variable `m` and pairing via the inner product. -/
noncomputable def EuclideanSpace.tonelliBilinCLM {k : ℕ} (m : Fin k) {S : Set ES(ℝ, k)}
    (hMS : MeasurableSet S) (hS : EssFiniteSnd (finIsolateEquivProd ℝ m '' S) volume volume) :
    Lp ℝ 2 (volume.restrict S) →L[ℝ] Lp ℝ 2 (volume.restrict S) →L[ℝ] ℝ :=
  (innerSL ℝ).bilinearComp (Lp.integralVarCLM m hMS hS) (Lp.integralVarCLM m hMS hS)

namespace PrimeGaps

open scoped Pointwise

/-- The continuous bilinear form obtained by pairing the `m`-coordinate marginals on
`𝓡(k - 1, 1 - ε)` of two functions on `𝓡(k, 1 + ε)`. -/
@[pg_tag "bg246" "def_j_eps"]
noncomputable def JEpsBilinCLM {k : ℕ} (ε : ℝ) (m : Fin k) :
    Lp ℝ 2 (volume.restrict (𝓡(k, 1 + ε))) →L[ℝ] Lp ℝ 2 (volume.restrict (𝓡(k, 1 + ε))) →L[ℝ] ℝ :=
  (innerSL ℝ).bilinearComp
    ((LpToLpRestrictCLM _ _ _ _ _ 𝓡(k - 1, 1 - ε)).comp (Lp.integralVarCLM m
      isClosed_scaledStdSimplex.measurableSet (.of_isCompact isCompact_scaledStdSimplex)))
    ((LpToLpRestrictCLM _ _ _ _ _ 𝓡(k - 1, 1 - ε)).comp (Lp.integralVarCLM m
      isClosed_scaledStdSimplex.measurableSet (.of_isCompact isCompact_scaledStdSimplex)))

/-- The quadratic form associated to `JEpsBilinCLM ε m`. -/
@[pg_tag "bg246" "def_j_eps"]
noncomputable def JEps {k : ℕ} (ε : ℝ) (m : Fin k) :
    QuadraticForm ℝ (Lp ℝ 2 (volume.restrict (𝓡(k, 1 + ε)))) :=
  (JEpsBilinCLM ε m).toBilinForm.toQuadraticMap


theorem JEps_apply {k : ℕ} {ε : ℝ} (m : Fin k) (f : Lp ℝ 2 (volume.restrict (𝓡(k, 1 + ε)))) :
    JEps ε m f = JEpsBilinCLM ε m f f := rfl


/-- The continuous bilinear form obtained by pairing the `m`-coordinate marginals of two
functions on the standard simplex. -/
@[pg_tag "bg246" "def_J_k"]
noncomputable def JBilinCLM {k : ℕ} (m : Fin k) :
    Lp ℝ 2 (volume.restrict (𝓡 k)) →L[ℝ] Lp ℝ 2 (volume.restrict (𝓡 k)) →L[ℝ] ℝ :=
  tonelliBilinCLM m isClosed_scaledStdSimplex.measurableSet <|
    .of_isCompact isCompact_scaledStdSimplex

/-- The quadratic form associated to `JBilinCLM m`. -/
@[pg_tag "bg246" "def_J_k"]
noncomputable def J {k : ℕ} (m : Fin k) : QuadraticForm ℝ (Lp ℝ 2 (volume.restrict (𝓡 k))) :=
  (JBilinCLM m).toBilinForm.toQuadraticMap


theorem J_apply {k : ℕ} (m : Fin k) (f : Lp ℝ 2 (volume.restrict (𝓡 k))) :
    J m f = JBilinCLM m f f := rfl



















end PrimeGaps
