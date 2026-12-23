module
public import LiftScale

@[expose] public section


/-! The quantities displayed by the worksheet. There is no numerical
cutoff on the analytic statement; the explicit bound holds from X = 16. -/
namespace GapTwo.Lift
open Strip Filter Finset Real Classical
open GapTwo.Moments
noncomputable section

theorem half_rate {X : ℕ} (h : 16 ≤ X) : 0 < ratioRate X ∧ ratioRate X ≤ 1/2 := by
  have a : exp 1 < log (16:ℝ) := by
    rw [show (16:ℝ) = 2^4 by norm_num,Real.log_pow]
    push_cast
    linarith only [Real.log_two_gt_d9,Real.exp_one_lt_d9]
  have l : exp 1 < log (X:ℝ) := a.trans_le (Real.log_le_log (by norm_num) (by exact_mod_cast h))
  have t : 1 < Drift.scale X :=
    (Real.lt_log_iff_exp_lt ((Real.exp_pos _).trans l)).mpr l
  have p : 0 < Drift.scale X := by linarith
  exact ⟨one_div_pos.mpr (by positivity), by unfold ratioRate; field_simp;linarith⟩





#print axioms half_rate
end
end GapTwo.Lift
