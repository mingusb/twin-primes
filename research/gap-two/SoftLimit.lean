import SoftControl

/-! On a dyadic interval we can choose the discount from the endpoint
alone so that the loss is little-o of X/log(X)^2. A lower bound on
this scale for the score would still require new prime information. -/
namespace GapTwo.Soft
open Strip Strip.Survivor.Ordinary Finset Filter Real
open scoped Topology
noncomputable section

def adaptive (X : ℕ) := (√(log X))⁻¹
def normal (X : ℕ) (t : ℝ) := t * (log X)^2 / X

theorem valid : ∀ᶠ X : ℕ in atTop, 0 < adaptive X ∧ adaptive X ≤ 1/2 ∧
    (adaptive X)^2 = (log X)⁻¹ := by
  filter_upwards [logX.eventually (eventually_gt_atTop 4)] with X a
  have p : 0 < log X := by linarith
  have b : (2:ℝ) ≤ √(log X) := by
    rw [Real.le_sqrt (by norm_num) p.le]
    linarith
  unfold adaptive
  exact ⟨by positivity, by rw [←one_div];gcongr, by rw [inv_pow,Real.sq_sqrt p.le]⟩

theorem cost_limit : Tendsto (fun X : ℕ =>
    normal X (((twins X).card:ℝ) - score (adaptive X) X)) atTop (𝓝 0) := by
  have t := envelope_limit.mul band_limit
  rw [zero_mul] at t
  apply squeeze_zero' _ _ t
  · filter_upwards [valid] with X h
    exact div_nonneg (mul_nonneg (sub_nonneg.mpr (sound h.1.le X)) (sq_nonneg _))
      (Nat.cast_nonneg _)
  filter_upwards [valid,Tail.nonempty,eventually_gt_atTop 1] with X h p g
  have l : 0 < log X := Real.log_pos (by exact_mod_cast g : 1 < (X:ℝ))
  have xp : 0 < (X:ℝ) := by exact_mod_cast (show 0 < X by omega)
  have m := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (total_cost h.1.le h.2.1 X) (sq_nonneg (log X))) xp.le
  refine m.trans_eq ?_
  dsimp only [Tail.avg]
  rw [h.2.2]
  field_simp

theorem asymptotic_iff (c : ℝ) :
    Tendsto (fun X : ℕ => normal X (score (adaptive X) X)) atTop (𝓝 c) ↔
    Tendsto (fun X : ℕ => normal X (twins X).card) atTop (𝓝 c) := by
  have t := cost_limit
  simp only [normal,sub_mul,sub_div] at t
  constructor
  · intro h
    have g := t.add h
    simpa only [normal,zero_add,sub_add_cancel] using g
  intro h
  have g := h.sub t
  simpa only [normal,sub_zero,sub_sub_cancel] using g

#print axioms cost_limit
#print axioms asymptotic_iff
end
end GapTwo.Soft
