module
public import EveryFactor

@[expose] public section


/-! An all-factor certificate. No cutoff, estimates, asymptotics, or
distribution assumptions enter the inequalities. The two evaluations
use only the same nonnegative weight at different arguments. -/
namespace GapTwo.Moments
open Strip Finset Filter Real Classical
open ArithmeticFunction hiding log
noncomputable section

theorem lower {r q : ℝ} (p : 0 ≤ r) (b : 1 ≤ q) (X : ℕ) :
    q * Soft.mass r X - Soft.mass (q*r) X ≤ (q-1) * ((Soft.twins X).card:ℝ) := by
  simp only [Soft.mass, Tail.total, Soft.twins, ←sum_boole, Finset.mul_sum, ←sum_sub_distrib]
  apply sum_le_sum
  intro n _
  have g := cardFactors_pos_iff_one_lt.mpr (show 1 < n+2 by omega)
  simp only [←cardFactors_eq_one_iff_prime]
  generalize cardFactors (n+2) = k at g ⊢
  by_cases h : k = 1
  · subst k
    norm_num
  rw [if_neg h,mul_zero,sub_nonpos,mul_pow]
  exact mul_le_mul_of_nonneg_right (le_self_pow₀ b (by omega)) (pow_nonneg p _)

theorem score_bound {r q : ℝ} (p : 0 ≤ r) (b : 1 ≤ q) (X : ℕ) :
    2*q * Soft.mass r X - (q+1)*Soft.mass (q*r) X ≤ (q-1)*Every.score (q*r) X := by
  rw [Every.geometric_eq]
  linarith only [lower p b X]

theorem double {r : ℝ} (p : 0 ≤ r) (X : ℕ) :
    2 * Soft.mass (r/2) X - Soft.mass r X ≤ ((Soft.twins X).card:ℝ) ∧
    4 * Soft.mass (r/2) X - 3 * Soft.mass r X ≤ Every.score r X := by
  have a := lower (div_nonneg p (show (0:ℝ) ≤ 2 by norm_num)) (show (1:ℝ) ≤ 2 by norm_num) X
  have b := score_bound (div_nonneg p (show (0:ℝ) ≤ 2 by norm_num)) (show (1:ℝ) ≤ 2 by norm_num) X
  rw [show 2*(r/2)=r by ring] at a b
  constructor <;> linarith only [a,b]




#print axioms lower
#print axioms double
end
end GapTwo.Moments
