import PowerCost
import SharpMass

/-! At s=1, a positive score would require a substantial number of
twins. This is stronger than simply finding one pair in the window. -/
namespace GapTwo.Graded
open Strip Filter Real
noncomputable section

theorem necessary : ∀ᶠ X : ℕ in atTop, 0 < Soft.score (ratio 1 X) X →
    forecast X / (180*(Drift.scale X)^3) < ((Soft.twins X).card:ℝ) := by
  filter_upwards [Moving.growth (k:=2) (by decide),Drift.scale_limit.eventually
    (eventually_gt_atTop 5),eventually_gt_atTop 1] with X t l x
  intro h
  have p : 0 < Drift.scale X := by linarith
  have a : 0 ≤ ratio 1 X := by unfold ratio;positivity
  have b : ratio 1 X ≤ 1 := by
    rw [ratio,rpow_one]
    exact inv_le_one_of_one_le₀ (by linarith)
  have m := sub_pos.mp (h.trans_le (grade a b (k:=2) (by decide) X))
  refine lt_of_le_of_lt ?_ m
  rw [ratio,rpow_one,inv_pow,inv_mul_eq_div,div_le_div_iff₀ (by positivity) (by positivity)]
  norm_num at t ⊢
  have g : (Drift.scale X)^2/5 ≤ (Drift.scale X/2)^2 - 1 := by nlinarith
  have i := (mul_le_mul_of_nonneg_right g (Moving.positive x).le).trans t
  linarith only [mul_le_mul_of_nonneg_right i (pow_nonneg p.le 3)]

theorem one_lower_bound :
    (∀ N : ℕ, ∃ X ≥ N, 0 < Soft.score (ratio 1 X) X) →
    ∀ N : ℕ, ∃ X ≥ N, forecast X / (180*(Drift.scale X)^3) < ((Soft.twins X).card:ℝ) := by
  obtain ⟨n,t⟩ := eventually_atTop.mp necessary
  intro h N
  obtain ⟨X,x,p⟩ := h (max n N)
  exact ⟨X,(le_max_right _ _).trans x,t _ ((le_max_left _ _).trans x) p⟩

#print axioms necessary
#print axioms one_lower_bound
end
end GapTwo.Graded
