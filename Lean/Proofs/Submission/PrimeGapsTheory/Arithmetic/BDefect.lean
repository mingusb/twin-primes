/-
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math
-/
module

public import Mathlib.Analysis.PSeries
public import Submission.PrimeGapsTheory.Arithmetic.MaynardWeight
public import Submission.PrimeGapsTheory.Foundations.SieveDatum

import Submission.PrimeGapsTheory.Tactic.PaperTag
import Submission.PrimeGapsTheory.Arithmetic.Mertens.Shared

/-!
# The multiplicative defect of a Maynard sieve datum

Properties of the multiplicative defect and its associated weighted sums.

## Main definitions

* `bTilde`: The totient-weighted multiplicative defect.

## Main results

* `bDefect_bound`: The defect has quadratic decay at primes.
* `h_eq_sum_bDefect_mul_a`: The sieve weight is the convolution of the defect and totient weight.
* `H_eq_sum_coprime`: The Selberg partial sum is supported on indices coprime to the modulus.
-/

@[expose] public section

open ArithmeticFunction PrimeGaps.MertensShared Real

open scoped ArithmeticFunction.Moebius Finset

namespace PrimeGaps.SieveDatum

variable (S : SieveDatum)

/-- For every prime `p ∤ V`, the defect obeys `|b(p)| ≤ (2 A₃ / A₁) · (1 / p²)`. -/
@[pg_tag "bg246" "slem_b_bound"]
theorem bDefect_bound (p : ℕ) (hp : p.Prime) (hpE : ¬ p ∣ S.V) :
    |S.bDefect p| ≤ (2 * S.A₃ / S.A₁) * (1 / p ^ 2) := by
  rw [S.bDefect_prime_eq p hp hpE]
  have hpR2 : (2 : ℝ) ≤ (p : ℝ) := mod_cast hp.two_le
  have hppos : (0 : ℝ) < (p : ℝ) := by linarith
  have hγlt : S.γ p < p := S.γ_lt p hp
  have hγnn : 0 ≤ S.γ p := S.γ_nonneg p
  have hA1pos : 0 < S.A₁ := S.A₁_pos
  have hA3nn : 0 ≤ S.A₃ := S.A₃_nonneg
  have hden1 : (0 : ℝ) < (p : ℝ) - S.γ p := by linarith
  have hden2 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hdensity : S.γ p / p ≤ 1 - S.A₁ := S.γ_density p hp
  have hlow1 : (p : ℝ) * S.A₁ ≤ (p : ℝ) - S.γ p := by
    nlinarith [(div_le_iff₀ hppos).mp hdensity]
  have hlow2 : (p : ℝ) / 2 ≤ (p : ℝ) - 1 := by linarith
  have hprod_pos : (0 : ℝ) < ((p : ℝ) - S.γ p) * ((p : ℝ) - 1) := mul_pos hden1 hden2
  have hprod_low : (p : ℝ) ^ 2 * (S.A₁ / 2) ≤ ((p : ℝ) - S.γ p) * ((p : ℝ) - 1) := by
    nlinarith [mul_le_mul hlow1 hlow2 (by positivity) (by positivity)]
  have happrox : |S.γ p - 1| ≤ S.A₃ / p := S.γ_approx p hp hpE
  have hnum_abs : |(p : ℝ) * (S.γ p - 1)| ≤ S.A₃ := by
    rw [abs_mul, abs_of_pos hppos]
    calc (p : ℝ) * |S.γ p - 1| ≤ (p : ℝ) * (S.A₃ / p) := by gcongr
      _ = S.A₃ := by field_simp
  rw [abs_div, abs_of_pos hprod_pos, div_le_iff₀ hprod_pos,
    show 2 * S.A₃ / S.A₁ * (1 / (p : ℝ) ^ 2) * (((p : ℝ) - S.γ p) * ((p : ℝ) - 1)) =
      (S.A₃ * (2 / (S.A₁ * (p : ℝ) ^ 2))) * (((p : ℝ) - S.γ p) * ((p : ℝ) - 1)) by ring]
  have h_pfac_bound : ((p : ℝ) - S.γ p) * ((p : ℝ) - 1) * (2 / (S.A₁ * p ^ 2)) ≥ 1 := by
    rw [ge_iff_le, ← div_le_iff₀ (by positivity : (0 : ℝ) < 2 / (S.A₁ * (p : ℝ) ^ 2)),
      show (1 : ℝ) / (2 / (S.A₁ * (p : ℝ) ^ 2)) = (p : ℝ) ^ 2 * (S.A₁ / 2) by field_simp]
    exact hprod_low
  calc |(p : ℝ) * (S.γ p - 1)| ≤ S.A₃ := hnum_abs
    _ = S.A₃ * 1 := by ring
    _ ≤ S.A₃ * (((p : ℝ) - S.γ p) * ((p : ℝ) - 1) * (2 / (S.A₁ * p ^ 2))) :=
        mul_le_mul_of_nonneg_left h_pfac_bound hA3nn
    _ = S.A₃ * (2 / (S.A₁ * p ^ 2)) * (((p : ℝ) - S.γ p) * ((p : ℝ) - 1)) := by ring

/-- The unnormalised `b̃(e) := b(e)·φ(e)/e`.  Multiplicative on coprime inputs,
supported on squarefree `e` coprime to `V`. -/
noncomputable def bTilde (e : ℕ) : ℝ := S.bDefect e * (Nat.totient e : ℝ) / e

/-- `|b̃(e)| ≤ |b(e)|`, since the weight `φ(e)/e` lies in `[0, 1]`. -/
theorem abs_bTilde_le_abs_bDefect (e : ℕ) : |S.bTilde e| ≤ |S.bDefect e| := by
  rcases Nat.eq_zero_or_pos e with rfl | he
  · simp [bTilde, bDefect]
  have hfrac_le : (e.totient : ℝ) / e ≤ 1 := by
    rw [div_le_one (mod_cast he)]
    exact_mod_cast Nat.totient_le e
  rw [bTilde, mul_div_assoc, abs_mul,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ (e.totient : ℝ) / e)]
  exact (mul_le_mul_of_nonneg_left hfrac_le (abs_nonneg _)).trans_eq (mul_one _)






add_to_pg "maynard" "def_a_dens" hfun
/-- `bDefect` packaged as an arithmetic function. -/
noncomputable def bArith : ArithmeticFunction ℝ :=
  ⟨S.bDefect, by
    unfold bDefect
    rw [if_neg]
    rintro ⟨hs, _⟩
    exact not_squarefree_zero hs⟩

/-- `S.bArith n = S.bDefect n`. -/
@[simp] theorem bArith_apply (n : ℕ) : S.bArith n = S.bDefect n :=
  congrFun (ArithmeticFunction.coe_mk _ _) n

/-- `S.bArith` is multiplicative. -/
theorem bArith_mult : S.bArith.IsMultiplicative := by
  rw [ArithmeticFunction.IsMultiplicative.iff_ne_zero]
  refine ⟨?_, ?_⟩
  · simp only [bArith_apply]
    unfold bDefect
    rw [if_pos ⟨squarefree_one, Nat.coprime_one_left S.V⟩]
    simp
  · intro m n _ _ hmn
    simpa using S.bDefect_mul m n hmn

/-- For squarefree `d`, `S.h d = ∏ p ∈ d.primeFactors, S.gStar p`. -/
theorem h_squarefree_eq_prod (d : ℕ) (hd : Squarefree d) :
    S.h d = ∏ p ∈ d.primeFactors, S.gStar p := by
  unfold h
  rw [S.gStar_squarefree_eq_prod d hd, show ((μ d : ℤ) : ℝ) ^ 2 = 1 from
    mod_cast moebius_sq_eq_one_of_squarefree hd, one_mul]

/-- For every squarefree `d ≥ 1` coprime to `V`, the Selberg summand `h` factors
as the Dirichlet convolution `b * a`: `h(d) = ∑_{e ∣ d} b(e) · a(d/e)`. -/
@[pg_tag "bg246" "slem_h_convolution"]
theorem h_eq_sum_bDefect_mul_a
    (d : ℕ) (hd_pos : 1 ≤ d) (hd_sqf : Squarefree d) (hd_cop : Nat.Coprime d S.V) :
    S.h d = ∑ e ∈ d.divisors, S.bDefect e * hfun (d / e) := by
  have hRHS : ∑ e ∈ d.divisors, S.bDefect e * hfun (d / e) = (S.bArith * hfun) d := by
    rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun a b ↦ S.bArith a * hfun b)]
    exact Finset.sum_congr rfl fun e _ ↦ by simp
  rw [hRHS, ← ArithmeticFunction.IsMultiplicative.prodPrimeFactors_add_of_squarefree
      S.bArith_mult hfun_isMultiplicative hd_sqf,
    ArithmeticFunction.prodPrimeFactors_apply (Nat.one_le_iff_ne_zero.mp hd_pos),
    S.h_squarefree_eq_prod d hd_sqf]
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hpV : ¬ p ∣ S.V := fun hpV ↦ hpp.ne_one
    (Nat.eq_one_of_dvd_one (hd_cop ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp) hpV))
  simp only [ArithmeticFunction.add_apply, bArith_apply, hfun_apply]
  rw [show S.bDefect p = S.gStar p - 1 / ((p : ℝ) - 1) by
      rw [S.bDefect_prime p hpp hpV, S.gStar_prime p hpp],
    show ((μ p : ℤ) : ℝ) ^ 2 = 1 from
      mod_cast moebius_sq_eq_one_of_squarefree hpp.squarefree,
    Nat.totient_prime hpp, show ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 by
      rw [Nat.cast_sub hpp.one_lt.le]; norm_num]
  ring

/-- For every `z > 0`, `H(z) = ∑_{d < z, (d, V) = 1} h(d)`: restricting the sum
defining `H(z)` to the terms coprime to `V` changes nothing. -/
@[pg_tag "bg246" "slem_h_support"]
theorem H_eq_sum_coprime (z : ℝ) : S.H z = ∑ d ∈ (Finset.range ⌈z⌉₊).filter
        (fun d : ℕ ↦ 0 < d ∧ (d : ℝ) < z ∧ Nat.Coprime d S.V), S.h d := by
  unfold H
  refine (Finset.sum_subset (fun d hd ↦ ?_) (fun d hd hnd ↦ ?_)).symm
  · simp only [Finset.mem_filter, Finset.mem_range] at hd ⊢
    exact ⟨hd.1, hd.2.1, hd.2.2.1⟩
  · simp only [Finset.mem_filter, Finset.mem_range] at hd hnd
    obtain ⟨hrange, hpos, hlt⟩ := hd
    apply S.h_eq_zero_of_gcd_gt_one
    have hg0 : Nat.gcd d S.V ≠ 0 := fun h0 ↦
      S.V_pos.ne' (Nat.eq_zero_of_gcd_eq_zero_right h0)
    have hg1 : Nat.gcd d S.V ≠ 1 := fun hcop ↦ hnd ⟨hrange, hpos, hlt, hcop⟩
    omega

end PrimeGaps.SieveDatum

end
