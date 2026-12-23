/-
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math
-/
module

public import Mathlib.Data.NNRat.Floor
public import Submission.PrimeGapsTheory.Arithmetic.LogDivSq
public import Submission.PrimeGapsTheory.Arithmetic.Mertens.TauK
public import Submission.PrimeGapsTheory.Foundations.SieveDatum

import Submission.PrimeGapsTheory.Tactic.PaperTag

/-!
# The removed-primes bound

Bounds for logarithmic sums over prime divisors removed by a squarefree modulus.

## Main definitions

* `ellV`: The logarithmic prime-divisor sum of a modulus.
* `intervalPrimeSum`: The weighted prime sum associated with a density function.

## Main results

* `ellV_le_two_L_add_const`: A uniform upper bound for `ellV`.
-/

@[expose] public section

open scoped BigOperators

namespace PrimeGaps

/-- The quantity $\ell_m = \sum_{p \mid m} \frac{\log p}{p-1}$, where the sum ranges over the
(distinct) prime divisors of `m`. For squarefree `m` these are exactly the primes appearing in its
factorization. -/
@[pg_tag "bg246" "def_ell_m"]
noncomputable def ellV (m : ℕ) : ℝ := ∑ p ∈ m.primeFactors, Real.log p / (p - 1)

/-- `ellV m` is nonnegative: every prime divisor `p` of `m` satisfies `p ≥ 2`, so both
`log p` and `p - 1` are nonnegative. -/
lemma ellV_nonneg (m : ℕ) : 0 ≤ ellV m :=
  Finset.sum_nonneg fun p hp ↦ div_nonneg (Real.log_natCast_nonneg p) <| by
    have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    linarith




/-- A constant in the upper bound for `∑_{p ≤ N} log p / p`. -/
noncomputable def Cmert : ℝ := Classical.choose WeightedDivisorSum.sum_log_div_prime_le

/-- For `N ≥ 2`, `∑_{p ≤ N} log p / p ≤ log N + Cmert`. -/
lemma mertens_upper (N : ℕ) (hN : 2 ≤ N) :
    ∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime, Real.log p / (p : ℝ) ≤ Real.log N + Cmert := by
  have hthis := Classical.choose_spec WeightedDivisorSum.sum_log_div_prime_le (N : ℝ)
    (by exact_mod_cast hN)
  rw [Nat.floor_natCast] at hthis
  have heq : (N + 1).primesBelow = (Finset.Icc 2 N).filter Nat.Prime := by
    rw [Nat.primesBelow_eq_filter_Ico_zero]
    ext p
    simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_Icc, Nat.lt_succ_iff]
    exact ⟨fun ⟨⟨_, hlt⟩, hp⟩ ↦ ⟨⟨hp.two_le, hlt⟩, hp⟩,
      fun ⟨⟨_, hle⟩, hp⟩ ↦ ⟨⟨Nat.zero_le _, hle⟩, hp⟩⟩
  rwa [heq] at hthis





end PrimeGaps
