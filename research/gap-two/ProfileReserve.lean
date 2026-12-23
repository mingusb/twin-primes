import ProfileCost

namespace GapTwo.Profile
open Strip Strip.Survivor Finset Filter Real Classical
open GapTwo.Chen GapTwo.Moments GapTwo.Lift
open ArithmeticFunction hiding log
open scoped Topology
noncomputable section

def target (X k : ℕ) := 0.34325 * Drift.scale X ^ k * forecast X / k.factorial
def request (X k : ℕ) := ⌈target X k⌉₊
def low (X : ℕ) := (primes X).filter fun p => degree p ≤ depth X

theorem small_requests : ∀ᶠ X : ℕ in atTop, (∑ k ∈ range (depth X), (request X k:ℝ)) ≤
    2 * depth X * (forecast X * Drift.scale X ^ depth X) := by
  filter_upwards [long.eventually (eventually_ge_atTop 1),
    Drift.scale_limit.eventually (eventually_gt_atTop 1)] with X x l
  have y : 1 ≤ forecast X := by
    have e := (le_div_iff₀ (by linarith : 0 < Drift.scale X)).mp x
    linarith
  have g : 0 < forecast X := by linarith
  have h : 0 < Drift.scale X := by linarith
  let b := forecast X * Drift.scale X ^ depth X
  have big : 1 ≤ b := one_le_mul_of_one_le_of_one_le y (one_le_pow₀ l.le)
  have v (k : ℕ) (i : k ∈ range (depth X)) : (request X k:ℝ) ≤ 2*b := by
    have a : 0 ≤ target X k := by unfold target;positivity
    have z : target X k ≤ b := by
      rw [target,div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos _))]
      have r := mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ l.le (mem_range.mp i).le) g.le
      have u : b ≤ b * k.factorial := le_mul_of_one_le_right (by linarith)
        (by exact_mod_cast Nat.factorial_pos k)
      change forecast X * Drift.scale X ^ k ≤ b at r
      linarith only [u,r,big]
    exact (Nat.ceil_lt_add_one a).le.trans (by linarith)
  refine (sum_le_sum v).trans_eq ?_
  rw [sum_const,card_range,nsmul_eq_mul]
  unfold b
  ring

theorem low_mass : ∀ᶠ X : ℕ in atTop,
    ((low X).card:ℝ) ≤ 13 * (forecast X * Drift.scale X ^ depth X) := by
  filter_upwards [mass_relative (show (0:ℝ) ≤ 1 by norm_num) (show (0:ℝ) < 1 by norm_num),
    Drift.scale_limit.eventually (eventually_gt_atTop 1),eventually_gt_atTop 1] with X h l x
  have a : 0 < Drift.scale X := by linarith
  have u : 0 < 1/Drift.scale X := by positivity
  have g : ((low X).card:ℝ) * (1/Drift.scale X)^depth X ≤ Soft.mass (1/Drift.scale X) X := by
    rw [←nsmul_eq_mul,←sum_const]
    unfold Soft.mass Tail.total
    refine (sum_le_sum ?_).trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun _ _ _ => by positivity))
    intro p w
    exact pow_le_pow_of_le_one u.le ((div_le_one a).mpr l.le) (mem_filter.mp w).2
  rw [div_pow,one_pow,←mul_div_assoc,mul_one,div_le_iff₀ (by positivity)] at g
  refine g.trans ?_
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right (h.trans (mul_le_mul_of_nonneg_right
    (by linarith only [Real.exp_one_lt_d9]) (Moving.positive x).le)) (by positivity)

#print axioms small_requests
#print axioms low_mass
end
end GapTwo.Profile
