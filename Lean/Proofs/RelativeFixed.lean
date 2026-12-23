module
public import RelativeMass

@[expose] public section


namespace GapTwo.Ford
open Strip Strip.Survivor Filter Finset Real Classical
noncomputable section

theorem relative_exception (j : ℕ) : ∀ᶠ X : ℕ in atTop,
    (j.factorial:ℝ) * (exceptional j X).card ≤ 0.008 * forecast X * Drift.scale X ^ j := by
  cases j with
  | zero =>
    filter_upwards with X
    simp only [exceptional,Nat.not_lt_zero,filter_false,card_empty,Nat.cast_zero,mul_zero]
    have e := positive_c₂
    unfold forecast
    positivity
  | succ j =>
    let C := 1.4 * divisor (j+1) * exp 1
    obtain ⟨Z,_,w⟩ := Tilt.upper
    have c := positive_c₂
    have p := dpos (j+1)
    have z : Tendsto (Tilt.height (divisor (j+1))) atTop atTop :=
      tendsto_power (show 0 < 1 / divisor (j+1) by positivity)
    filter_upwards [w,z.eventually (eventually_ge_atTop Z),
      Drift.scale_limit.eventually (eventually_gt_atTop 1),
      Drift.scale_limit.eventually (eventually_ge_atTop (125*C*((j+1).factorial:ℝ)/(2*c₂)))]
      with X t u l v
    have h : 0 < Drift.scale X := by linarith
    have a : 0 ≤ (Drift.scale X)⁻¹ := by positivity
    have b := inv_lt_one_of_one_lt₀ l
    have r : ((exceptional (j+1) X).card:ℝ) * (Drift.scale X)⁻¹ ^ j ≤ C * Sharp.size X := by
      have y := t (divisor (j+1)) (by unfold divisor;push_cast;linarith [Nat.cast_nonneg (α:=ℝ) j])
        u _ a b
      rw [inv_mul_cancel₀ h.ne'] at y
      rw [←nsmul_eq_mul,←sum_const]
      refine (sum_le_sum ?_).trans ((sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        (fun _ _ _ => pow_nonneg a _)).trans y)
      intro p m
      exact pow_le_pow_of_le_one a b.le (Nat.le_of_lt_succ (mem_filter.mp m).2)
    rw [inv_pow,←div_eq_mul_inv,div_le_iff₀ (by positivity)] at r
    refine (mul_le_mul_of_nonneg_left r (Nat.cast_nonneg (α:=ℝ) (j+1).factorial)).trans ?_
    have d : 0 ≤ Sharp.size X * Drift.scale X ^ j := by unfold Sharp.size;positivity
    rw [div_le_iff₀ (by positivity)] at v
    rw [pow_succ,show forecast X = 2*c₂*Sharp.size X by unfold forecast Sharp.size;ring]
    linarith only [mul_le_mul_of_nonneg_right v d]


theorem relative (j : ℕ) : ∀ᶠ X : ℕ in atTop,
    ((Tail.few X (j+1)).card:ℝ) ≤ 4.04 / j.factorial * forecast X * Drift.scale X^j := by
  filter_upwards [relative_bulk j,relative_exception j,eventually_gt_atTop 1] with X b e x
  have h := mul_le_mul_of_nonneg_left (count x j) (Nat.cast_nonneg (α:=ℝ) j.factorial)
  have t : 0 < (j.factorial:ℝ) := by positivity
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ t]
  linarith only [h,e,b]

#print axioms relative
end
end GapTwo.Ford
