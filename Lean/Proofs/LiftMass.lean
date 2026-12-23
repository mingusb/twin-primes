module
public import LiftTargets

@[expose] public section


namespace GapTwo.Moments
open Strip Filter Finset Real Classical
open scoped Topology
noncomputable section

theorem relative_partial (n : ℕ) {c : ℝ} (v : 0 ≤ c) : ∀ᶠ X : ℕ in atTop,
    (∑ i ∈ range n, term (c/Drift.scale X) X (i+1)) ≤
      4.04*(exp c - 1)*forecast X := by
  have u : ∀ᶠ X : ℕ in atTop, ∀ i ∈ range n,
      ((Tail.few X (i+1+1)).card:ℝ) ≤
        4.04 / (i+1).factorial * forecast X * Drift.scale X^(i+1) :=
    (eventually_all_finset _).mpr (fun i _ => Ford.relative (i+1))
  filter_upwards [u, Drift.scale_limit.eventually (eventually_gt_atTop 0)] with X h l
  have z : 0 ≤ forecast X := by have p := positive_c₂;unfold forecast;positivity
  have g (i : ℕ) (m : i ∈ range n) : term (c/Drift.scale X) X (i+1) ≤
      4.04 * forecast X * (c^(i+1)/(i+1).factorial) := by
    have t : Thin.exactCount X (i+1+1) ⊆ Tail.few X (i+1+1) :=
      fun _ a => mem_filter.mpr ⟨(mem_filter.mp a).1,(mem_filter.mp a).2.le⟩
    refine (mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (card_le_card t)).trans
      (h i m)) (pow_nonneg (div_nonneg v l.le) (i+1))).trans_eq ?_
    rw [div_pow]
    field_simp
  refine (sum_le_sum g).trans ?_
  have f := Real.sum_le_exp_of_nonneg v (n+1)
  rw [sum_range_succ'] at f
  norm_num only [pow_zero,Nat.factorial_zero,Nat.cast_one,div_one] at f
  rw [←Finset.mul_sum,mul_right_comm (4.04:ℝ) (exp c - 1)]
  exact mul_le_mul_of_nonneg_left (le_sub_iff_add_le.mpr f) (by positivity)


theorem mass_relative {c ε : ℝ} (v : 0 ≤ c) (e : 0 < ε) :
    ∀ᶠ X : ℕ in atTop,
      Soft.mass (c/Drift.scale X) X ≤ (4.04*exp c + ε)*forecast X := by
  let B := 5.6014 * exp (2*c) + 1
  have t := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_const B
  rw [zero_mul] at t
  have d := positive_c₂
  obtain ⟨n,p⟩ := (t.eventually (gt_mem_nhds (show 0 < ε*(2*c₂) by positivity))).exists
  filter_upwards [relative_partial n v,Tilt.critical (show 0 ≤ 2*c by positivity) zero_lt_one,
    Drift.scale_limit.eventually (eventually_gt_atTop 0),Ford.relative 0] with X h g l a
  rw [mul_div_assoc] at g
  have small : (1/2:ℝ)^n * Soft.mass (2*(c/Drift.scale X)) X ≤ ε*forecast X := by
    refine (mul_le_mul_of_nonneg_left g (by positivity : 0 ≤ (1/2:ℝ)^n)).trans ?_
    rw [←mul_assoc,show forecast X = 2*c₂*Sharp.size X by unfold forecast Sharp.size;ring,←mul_assoc ε]
    exact mul_le_mul_of_nonneg_right p.le (by unfold Sharp.size; positivity)
  have inc : Soft.twins X ⊆ Tail.few X 1 := by
    intro p m
    obtain ⟨u,b⟩ := mem_filter.mp m
    exact mem_filter.mpr ⟨u,(ArithmeticFunction.cardFactors_apply_prime b).le⟩
  norm_num at a
  have l₀ := (Nat.cast_le.mpr (card_le_card inc)).trans a
  have w := (split (div_nonneg v l.le) X n).trans (add_le_add h small)
  unfold penalty at w
  linarith only [w,l₀]

#print axioms mass_relative
end
end GapTwo.Moments
