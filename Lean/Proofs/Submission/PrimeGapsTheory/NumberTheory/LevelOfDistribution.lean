/-
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math
-/
module


public import Submission.PrimeGapsTheory.NumberTheory.PrimeCountingSubset

import Submission.PrimeGapsTheory.Tactic.PaperTag

/-! # Level of distribution

The level of distribution of a set of natural numbers: a measure of how far one can push
equidistribution of the set over residue classes on average over the modulus.

## Main definitions

* `Nat.HasLevelOfDistribution`: the set `S` has level of distribution `θ` relative to `Ξ`.

## Implementation notes

The level of distribution is usually defined for a set of primes. Since it makes no difference
whether one considers the set of primes or its intersection with a set `S`, we define it for an
arbitrary `S` instead; `hasLevelOfDistribution_inter_Prime` records that the two agree.
-/

@[expose] public section

open Real

namespace Nat

/-- A set `S` of natural numbers has level of distribution `θ : ℝ` with respect to `Ξ : ℕ` if for
all `A > 1`, there is some constant `c > 0` such that for all `x ≥ 3`,
$$\sum_{\substack{q \leq x^{\theta} \\ (q, Ξ) = 1}} \max_{(q, a) = 1}
\left\lvert \pi_S(x; q, a) - \frac{\pi_S(X)}{\varphi(q)} \right\rvert ≤ C A \frac{X}{\log(X)}$$. -/
@[pg_tag "bg246" "def_level_of_distribution"]
def HasLevelOfDistribution (S : Set ℕ) (θ : ℝ) (Ξ : ℕ) : Prop :=
  ∀ A ≥ (1 : ℝ), ∃ c > (0 : ℝ), ∀ x ≥ (3 : ℝ),
    ∑ q ∈ Finset.Icc (1 : ℕ) ⌊x ^ θ⌋₊ with Nat.gcd q Ξ = 1,
      ⨆ a : (ZMod q)ˣ, |(π[S](x; q, a) : ℝ) - (π[S](x) : ℝ) / q.totient| ≤ c * x / (Real.log x) ^ A






end Nat
