import FullLimit
import UnboundedTest

/-! Work with the actual signed difference for the specified rate.
All sums here are over prime starts p in (X,2X]. -/
namespace GapTwo.Moments
open Strip Filter Finset Real Classical
open ArithmeticFunction hiding log
noncomputable section

def gap (r : ℝ) (X : ℕ) := 2 * Soft.mass (r/2) X - Soft.mass r X
def margin (X : ℕ) := gap (ratioRate X) X
def deduction (r : ℝ) (k : ℕ) :=
  r^(k-1) - 2*(r/2)^(k-1) + (if k = 1 then (1:ℝ) else 0)
def loss (r : ℝ) := Tail.total (deduction r)

theorem identity (r : ℝ) (X : ℕ) :
    gap r X = ((Soft.twins X).card:ℝ) - loss r X := by
  simp only [gap,Soft.mass,Soft.twins,loss,Tail.total,deduction,←sum_boole,
    ←cardFactors_eq_one_iff_prime,Finset.mul_sum,←sum_sub_distrib]
  apply sum_congr rfl
  intro p _
  ring

theorem pass_iff (X : ℕ) :
    passes X ↔ loss (ratioRate X) X < ((Soft.twins X).card:ℝ) := by
  change Soft.mass (ratioRate X) X < 2 * Soft.mass (ratioRate X/2) X ↔ _
  rw [←sub_pos,←gap,identity,sub_pos]

theorem nonnegative {r : ℝ} (a : 0 ≤ r) (k : ℕ) (d : 1 ≤ k) :
    0 ≤ deduction r k := by
  by_cases e : k = 1
  · norm_num [deduction,e]
  rw [deduction,if_neg e,add_zero,sub_nonneg,div_pow,←mul_div_assoc,
    div_le_iff₀ (by positivity),mul_comm]
  exact mul_le_mul_of_nonneg_left (le_self_pow₀ (by norm_num) (by omega)) (pow_nonneg a _)

theorem first (r : ℝ) : deduction r 1 = 0 ∧ deduction r 2 = 0 := by
  norm_num [deduction]
  ring

theorem rest {r : ℝ} (a : 0 ≤ r) {k : ℕ} (b : 3 ≤ k) :
    r^(k-1)/2 ≤ deduction r k := by
  have f := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by omega : 2 ≤ k-1)
  have g := mul_le_mul_of_nonneg_left f (pow_nonneg a (k-1))
  rw [deduction,if_neg (by omega : k ≠ 1),add_zero,div_pow]
  have u : 0 < (2:ℝ)^(k-1) := by positivity
  field_simp
  linarith only [g]

theorem strict_test :
    arbitrarily passes ↔ ∀ N : ℕ, ∃ X ≥ N, 0 < margin X := by
  simp only [arbitrarily,passes,margin,gap,sub_pos]

theorem denial :
    ¬ arbitrarily passes ↔ ∀ᶠ X : ℕ in atTop, margin X ≤ 0 := by
  rw [strict_test,eventually_atTop]
  push Not
  rfl

#print axioms identity
#print axioms rest
#print axioms denial
end
end GapTwo.Moments
