import ProfilePayment

namespace GapTwo.Profile
open Strip Strip.Survivor Finset Filter Real Classical
open GapTwo.Chen GapTwo.Moments GapTwo.Lift
open ArithmeticFunction hiding log
open scoped Topology
noncomputable section

def statistic (X : ℕ) (tag : ℕ → ℕ) (f : ℕ → ℕ → ℝ) :=
  ∑ p ∈ primes X, f p (tag p)

theorem stability (X : ℕ) (tag : ℕ → ℕ) (f : ℕ → ℕ → ℝ) (u : ∀ p j, |f p j| ≤ 1) :
    |statistic X tag f - statistic X degree f| ≤ 2 * (edits X tag).card := by
  rw [statistic,statistic,←sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [edits,mul_comm,←nsmul_eq_mul,←sum_const,sum_filter]
  apply sum_le_sum
  intro p _
  split
  next => exact (abs_sub _ _).trans (by linarith only [u p (tag p),u p (degree p)])
  next h => rw [not_ne_iff.mp h,sub_self,abs_zero]

theorem negligible {δ ε : ℝ} (a : 0 < δ) (b : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, 2 * budget X ≤ δ * forecast X * log (X:ℝ)^ε := by
  filter_upwards [affordable (show 0 < ε/2 by positivity),eventually_gt_atTop 1,
    Drift.scale_limit.eventually (eventually_ge_atTop (4/(δ*ε)))] with X u x l
  let z := ε/2 * Drift.scale X
  have c : 2 ≤ δ * exp z := by
    have k := (div_le_iff₀ (by positivity : 0 < δ*ε)).mp l
    have t := mul_le_mul_of_nonneg_left (Real.add_one_le_exp z) a.le
    unfold z at *
    linarith only [k,t,a]
  rw [Real.rpow_def_of_pos (Real.log_pos (by exact_mod_cast x)),
    show log (log (X:ℝ)) * ε = z+z by unfold z Drift.scale;ring,Real.exp_add,budget]
  have j := Moving.positive x
  have t : 0 < Drift.scale X := (by positivity : 0 < 4/(δ*ε)).trans_le l
  have v := mul_le_mul c u (by positivity) (by positivity)
  rw [mul_left_comm]
  exact (mul_le_mul_of_nonneg_left v j.le).trans_eq (by unfold z;ring)

#print axioms stability
#print axioms negligible
end
end GapTwo.Profile
