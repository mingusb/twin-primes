/-
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math
-/
module

public import Submission.PrimeGapsTheory.Sieve.PermissibleSupport.Basic
public import Submission.PrimeGapsTheory.Sieve.Sums
public import Submission.PrimeGapsTheory.Foundations.SieveDatum

import Submission.PrimeGapsTheory.Tactic.PaperTag

/-!
# From positive sieve sums to small prime gaps

Combinatorial deductions from positivity of a sieve sum to bounded consecutive prime gaps.

## Main definitions

* `ContainsAtLeastPrimes`: The assertion that an interval contains a prescribed number of primes.

## Main results

* `lem_S_positive_implies_primes`: A positive weighted prime-count sum has a summand whose
  prime count meets the target.
* `maynardTao_endgame`: Positivity of the combined sieve sum yields infinitely many prime-rich
  translates.
* `frequently_prime_gap_le_of_frequently_interval`: Frequent prime-rich intervals yield frequent
  bounded prime gaps.
-/

@[expose] public section

open scoped Finset
open scoped BigOperators

namespace PrimeGaps


end PrimeGaps

namespace PrimeGaps

open Filter Finset

variable {k : ℕ}

open scoped PrimeGaps.sieveModulus in
/-- **Positivity of the combined sum forces a good `n` in the sieve window.** If
`0 < S₂ h l N w₀ − ρ · S₁ h l N w₀`, then some `n` in the sum's index set (i.e. `N < n ≤ 2N`
with `(n : ZMod (W N)) = w₀`) has strictly more than `ρ` primes among `n + h₁,
  …, n + h_k`.
-/
theorem exists_prime_count_gt_of_S_pos (h : Fin k → ℕ) (l : (Fin k → ℕ) → ℝ)
    (ρ : ℝ) (N : ℕ) (w₀ : ZMod (W N))
    (hS : 0 < S₂ h l N w₀ - ρ * S₁ h l N w₀) :
    ∃ n ∈ (Ioc N (2 * N)).filter (fun n : ℕ ↦ (n : ZMod (W N)) = w₀),
      ρ < (#{i : Fin k | (n + h i).Prime} : ℝ) := by
  by_contra! hcon
  have hle : S₂ h l N w₀ ≤ ρ * S₁ h l N w₀ := by
    unfold S₂ S₁
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun n hn ↦ mul_le_mul_of_nonneg_right (hcon n hn) w_nonneg
  linarith

/-- `⌊ρ + 1⌋ ≤ m` for a real `ρ < m`. -/
theorem floor_add_one_le_of_lt_natCast {ρ : ℝ} {m : ℕ} (hρ : ρ < m) : ⌊ρ + 1⌋ ≤ (m : ℤ) := by
  rw [Int.floor_add_one]
  exact Int.floor_lt.mpr (by exact_mod_cast hρ)

open scoped PrimeGaps.sieveModulus in
/-- **Maynard–Tao endgame.** Fix an admissible tuple `h : Fin k → ℕ`, a target constant `ρ`,
and compatible residues `v₀ N ∈ ZMod (W N)`. If for every sufficiently
large `N` there is a weight `l : (Fin k → ℕ) →₀ ℝ` such that
`S₂ h l N (v₀ N) − ρ · S₁ h l N (v₀ N) > 0`, then there are infinitely many
`n : ℕ` for which at least `⌊ρ + 1⌋` of `n + h₁, …, n + h_k` are prime. -/
@[pg_tag "bg246" "lem_infinitely_many"]
theorem maynardTao_endgame (h : Fin k → ℕ) (ρ : ℝ) (v₀ : ∀ N, ZMod (W N))
    (hpos : ∀ᶠ N in atTop, ∃ l : (Fin k → ℕ) →₀ ℝ, 0 < S₂ h l N (v₀ N) - ρ * S₁ h l N (v₀ N)) :
    {n : ℕ | ⌊ρ + 1⌋ ≤ (#{i : Fin k | (n + h i).Prime} : ℤ)}.Infinite := by
  refine Set.infinite_of_not_bddAbove (not_bddAbove_iff.mpr fun M ↦ ?_)
  obtain ⟨N, ⟨l, hS⟩, hNM⟩ := (hpos.and (eventually_ge_atTop M)).exists
  obtain ⟨n, hn_mem, hn_gt⟩ := exists_prime_count_gt_of_S_pos h l ρ N (v₀ N) hS
  rw [mem_filter, mem_Ioc] at hn_mem
  exact ⟨n, floor_add_one_le_of_lt_natCast hn_gt, hNM.trans_lt hn_mem.1.1⟩

end PrimeGaps

open Filter

namespace PrimeGaps


end PrimeGaps

namespace Nat




end Nat

namespace PrimeGaps




end PrimeGaps
