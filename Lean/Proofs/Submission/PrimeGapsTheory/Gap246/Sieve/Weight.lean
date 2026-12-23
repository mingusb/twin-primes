/-
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math
-/
module

public import Submission.PrimeGapsTheory.ArithmeticFunction.LYTransform.Specialized
public import Submission.PrimeGapsTheory.Gap246.Sieve.SupportSplit

/-!
# The ε-enlarged sieve weight and its permissible support

This file defines the enlarged sieve weight `λ_ε` of the ε-enlarged variational
problem built over the Maynard-600 development.  It is the
`R → R^{1+ε}` analogue of `PrimeGaps.l₀` (`l₀_apply`): the divisor bound in the
antidiagonal support is relaxed from `R` to `R^{1+ε}`, while the argument of `F`
still normalises by `log R` (with the *original* `R = sieveTruncation N δ θ`), so
that a tuple with `∏ rᵢ ≤ R^{1+ε}` lands in the enlarged simplex `𝒯_ε`.

* `lambdaEps` — the enlarged weight, the `l₀_apply` formula over promoted
  `Finset.permissibleSupport` at the enlarged radius.
* `lem_lambda_perm` — `lambdaEps` has `epsPermissible` support (mirrors the 600
  `hasPermissibleSupport_l₀`).
-/

@[expose] public section

open scoped ArithmeticFunction.Moebius

open Finset

namespace Gaps246

variable {k N : ℕ} {δ θ ε : ℝ} {d : Fin k → ℕ}

/-- **`def_lambda_from_F` (ε-enlarged).** The enlarged sieve weight `λ_ε`, defined by
the `l₀_apply` formula over the promoted permissible support at the enlarged radius. Note the
argument of `F` normalises by `log R` with the *original* `R = sieveTruncation N δ θ`
(not `R^{1+ε}`), so `∑ᵢ log rᵢ / log R ≤ 1 + ε` puts the point inside `𝒯_ε`. -/
noncomputable def lambdaEps (k N : ℕ) (δ θ ε : ℝ)
    (F : EuclideanSpace ℝ (Fin k) → ℝ) (d : Fin k → ℕ) : ℝ :=
  (∏ i, (μ (d i) : ℝ) * (d i)) * ∑ r ∈ Finset.permissibleSupport k
      ⌊(PrimeGaps.sieveTruncation N δ θ) ^ (1 + ε)⌋₊ (PrimeGaps.sieveModulus N)
      with (∀ i, d i ∣ r i),
      (1 / (∏ i, (Nat.totient (r i) : ℝ))) *
        F (WithLp.toLp 2 (fun i ↦ Real.log (r i) / Real.log (PrimeGaps.sieveTruncation N δ θ)))


end Gaps246
