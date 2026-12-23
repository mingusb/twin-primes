module
public import Strip.SurvivorWindow

@[expose] public section


/-! Optimising *only the main term* over ordinary levels. The sum of
progression errors has a different support for every level. This result
does not compare the signs or sizes of those sums. -/
namespace Strip.Survivor.Ordinary
open Filter Real Finset Classical
noncomputable section

theorem increasing {α β : ℝ} (a : 6/11 < α) (b : α < β) (c : β ≤ 5/8) :
    coefficient α < coefficient β := by
  let u := α/(3/11)-1
  let v := β/(3/11)-1
  have ap : 0 < α := by linarith
  have bp : 0 < β := by linarith
  have up : 0 < u := by unfold u; linarith
  have vp : 0 < v := by unfold v; linarith
  have y : log v < 1 := (Real.log_le_sub_one_of_pos vp).trans_lt (by unfold v;linarith)
  have k := Real.log_le_sub_one_of_pos (div_pos up vp)
  rw [Real.log_div up.ne' vp.ne'] at k
  have l : log u - log v ≤ (u-v)/v := by
    rwa [sub_div,div_self vp.ne']
  have z : β*((u-v)/v) < α-β := by
    rw [←mul_div_assoc,div_lt_iff₀ vp]
    unfold u v
    nlinarith only [b]
  have m := (mul_le_mul_of_nonneg_left l bp.le).trans_lt z
  have n := mul_lt_mul_of_pos_left y (sub_pos.mpr b)
  change 2/α * log u < 2/β * log v
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_lt_div_iff₀ ap bp]
  linarith only [m,n]

theorem best {α : ℝ} (a : 6/11 < α) (b : α ≤ 5/8) :
    coefficient α ≤ coefficient (5/8) := by
  rcases b.eq_or_lt with rfl|h
  · exact le_rfl
  exact (increasing a h le_rfl).le

theorem endpoint_value : 0.8189867972 < coefficient (5/8) ∧
    coefficient (5/8) < 0.8189867973 := by
  have l := Real.sum_range_le_log_div (by norm_num : (0:ℝ) ≤ 7/55)
    (by norm_num) 7
  have u : log (31/24) < 0.25593337415625 := by
    apply (Real.log_lt_iff_lt_exp (by norm_num)).mpr
    apply lt_of_lt_of_le _ (Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 0.25593337415625) 12)
    norm_num [Finset.sum_range_succ,Nat.factorial]
  norm_num [coefficient,Finset.sum_range_succ] at l ⊢
  constructor <;> linarith only [l,u]

#print axioms best
#print axioms endpoint_value
end
end Strip.Survivor.Ordinary
