module
public import PoolControlled

@[expose] public section

namespace GapTwo.Pool
open Strip Strip.Triple Filter Finset Real Classical
noncomputable section

open GapTwo.Quad in
theorem reciprocal : ∀ᶠ X : ℕ in atTop, (∑ m ∈ group X, (1:ℝ)/m) ≤ 0.007 := by
  have u : log (0.25/0.218) < 0.14 := by
    apply (Real.log_lt_iff_lt_exp (by norm_num)).mpr
    apply lt_of_lt_of_le _ (Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 0.14) 4)
    norm_num [sum_range_succ,Nat.factorial]
  have v : log (0.261/0.218) < 0.182 := by
    apply (Real.log_lt_iff_lt_exp (by norm_num)).mpr
    apply lt_of_lt_of_le _ (Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 0.182) 4)
    norm_num [sum_range_succ,Nat.factorial]
  have w : log (0.282/0.218) < 0.26 := by
    apply (Real.log_lt_iff_lt_exp (by norm_num)).mpr
    apply lt_of_lt_of_le _ (Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 0.26) 4)
    norm_num [sum_range_succ,Nat.factorial]
  filter_upwards [row_bound (by norm_num) u,row_bound (by norm_num) v,
    row_bound (by norm_num) w] with X a b c
  have l := mul_le_mul b.le c.le (row_pos X _) (by norm_num)
  have y := mul_le_mul a.le l (mul_nonneg (row_pos X _) (row_pos X _)) (by norm_num)
  exact (volume X).trans (y.trans (by norm_num))

theorem blocks_cost (k : ℕ) : ∀ᶠ X : ℕ in atTop,
    (∑ m ∈ blocks k X, (1:ℝ)/m) ≤ mass k X * 0.007 := by
  filter_upwards [reciprocal] with X h
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (by unfold mass; apply sum_nonneg; intros; positivity
    : 0 ≤ mass k X))
  unfold blocks
  refine (sum_image_le_of_nonneg (by intros;positivity)).trans_eq ?_
  rw [sum_product,mass,sum_mul]
  apply sum_congr rfl
  intro a _
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro q _
  simp [mul_comm]

theorem volume (k : ℕ) : ∀ᶠ X : ℕ in atTop,
    Packet.total X (blocks k) ≤ 0.04 * mass k X := by
  filter_upwards [prepared k,blocks_cost k,eventually_gt_atTop 1,
    power_gap (C:=(4:ℝ)^(1-1/5:ℝ)) (by norm_num : (1:ℝ)-1/5 < 0.81)] with X h c x g
  have xp : 1 < (X:ℝ) := by exact_mod_cast x
  have z : 0 < (X:ℝ) := by linarith
  have l := Real.log_pos xp
  have u : ∀ m ∈ blocks k X, weight X m ≤ 5.5 * ((1:ℝ)/m) := by
    intro m t
    obtain ⟨a,_,b⟩ := h m t
    rw [scale_cast,Real.mul_rpow (by norm_num : (0:ℝ) ≤ 4) (by positivity)] at b
    have y := Real.log_le_log (Nat.cast_pos.mpr a) (b.trans g)
    rw [Real.log_rpow z] at y
    have v := (div_le_iff₀ l).mpr y
    rw [weight,mul_one_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [kernel,div_le_iff₀ (by linarith only [v])]
    linarith only [v]
  have r := sum_le_sum u
  rw [←Finset.mul_sum] at r
  have d : 0 ≤ mass k X := sum_nonneg (fun _ _ => by positivity)
  unfold Packet.total
  linarith only [d,r,c]

#print axioms volume
end
end GapTwo.Pool
