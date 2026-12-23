/-
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math
-/
module

public import Submission.PrimeGapsTheory.NumberTheory.LevelOfDistribution

import Submission.PrimeGapsTheory.Tactic.PaperTag

/-! # The Bombieri-Vinogradov theorem

The Bombieri-Vinogradov theorem, packaged as a proposition that is carried as a hypothesis
throughout the development, together with its standard reformulations.

## Main definitions

* `BombieriVinogradov`: the assertion that `ℕ` has level of distribution `θ` for all `θ < 1 / 2`.

## Main results

* `hasLevelOfDistribution_Prime`: the primes have level of distribution `θ` for all `θ < 1 / 2`.
* `bombieriVinogradov_explicit`: the estimate with an explicit constant.
* `bombieriVinogradov_bigO`: the estimate in big-`O` form.
-/

@[expose] public section

open Nat Real Finset Filter Asymptotics

/-- The **Bombieri-Vinogradov Theorem**, as a proposition.

`ℕ` has level of distribution `θ` for all `θ < 1 / 2`.

This will be a hypothesis throughout.
-/
def BombieriVinogradov : Prop :=
  ∀ θ < (1 / 2 : ℝ), ∀ A ≥ (1 : ℝ), ∃ c > (0 : ℝ), ∀ x ≥ (3 : ℝ),
    ∑ q ∈ Icc (1 : ℕ) ⌊x ^ θ⌋₊, ⨆ a : (ZMod q)ˣ, |(π(x; q, a) - π(x) / φ q : ℝ)| ≤ c * x / x.log ^ A

theorem BombieriVinogradov.hasLevelOfDistribution (hBV : BombieriVinogradov)
    {θ : ℝ} (hθ : θ < 1 / 2) : HasLevelOfDistribution Set.univ θ 1 := by
  simpa [HasLevelOfDistribution] using hBV _ hθ



