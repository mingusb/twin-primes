/-
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math
-/
module

public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Data.Int.ConditionallyCompleteOrder
public import Mathlib.Data.Int.Star
public import Mathlib.Data.Nat.Factorization.Root
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius

import Submission.PrimeGapsTheory.Tactic.PaperTag

/-!
# The Möbius function and an LCM pairing

A Möbius divisor identity and a bijection between paired divisors with prescribed least common
multiple.

## Main definitions

* `inDomain`: The domain condition for the LCM pairing.
* `inCodomain`: The codomain condition for the LCM pairing.
* `Phi`: The forward map of the LCM pairing.
* `Psi`: The candidate inverse of the LCM pairing.

## Main results

* `moebius_sq_eq_sum_moebius_of_sq_dvd`: A divisor-sum formula for the square of the Möbius
  function.
-/

@[expose] public section

open ArithmeticFunction

open scoped ArithmeticFunction.Moebius

namespace ArithmeticFunction

/-- For every positive integer $v$, the square of the Moebius function equals the sum of $\mu(e)$
over all positive integers $e$ (equivalently, divisors $e$ of $v$) such that $e^2 \mid v$. Since
$v \ge 1$, the condition $e^2 \mid v$ implies $e \mid v$, so restricting the index set to
`v.divisors` does not change the sum. -/
@[pg_tag "bg246" "slem_mu2_sqfree_inv"]
theorem moebius_sq_eq_sum_moebius_of_sq_dvd (v : ℕ) (hv : 0 < v) :
    (μ v) ^ 2 =
      ∑ e ∈ v.divisors with e ^ 2 ∣ v, μ e := by
  set w := Nat.floorRoot 2 v with hw_def
  have hw0 : w ≠ 0 := by
    rw [hw_def, Nat.floorRoot_ne_zero]
    exact ⟨two_ne_zero, hv.ne'⟩
  have hset : {e ∈ v.divisors | e ^ 2 ∣ v} = w.divisors := by
    ext e
    simp only [Finset.mem_filter, Nat.mem_divisors]
    refine ⟨fun ⟨_, he⟩ ↦ ?_, fun ⟨he, _⟩ ↦ ?_⟩
    · rw [hw_def, ← Nat.pow_dvd_iff_dvd_floorRoot]
      exact ⟨he, hw0⟩
    · have he2 : e ^ 2 ∣ v := (Nat.pow_dvd_iff_dvd_floorRoot).mpr (hw_def ▸ he)
      exact ⟨⟨(dvd_pow_self e (n := 2) two_ne_zero).trans he2, hv.ne'⟩, he2⟩
  have hsum : (∑ e ∈ w.divisors, μ e) = (1 : ArithmeticFunction ℤ) w := by
    rw [← ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.moebius_mul_coe_zeta]
  rw [hset, hsum, ArithmeticFunction.one_apply, ArithmeticFunction.moebius_sq]
  have hiff : w = 1 ↔ Squarefree v := by
    refine ⟨fun hw1 x hx ↦ ?_, fun hsf ↦ ?_⟩
    · have hxw : x ∣ w := by
        rw [hw_def, ← Nat.pow_dvd_iff_dvd_floorRoot, sq]
        exact hx
      rw [hw1, Nat.dvd_one] at hxw
      exact hxw ▸ isUnit_one
    · exact Nat.isUnit_iff.mp (hsf w (sq w ▸ (hw_def ▸ Nat.floorRoot_pow_dvd : w ^ 2 ∣ v)))
  simp only [hiff]

end ArithmeticFunction

namespace PrimeGaps









end PrimeGaps
