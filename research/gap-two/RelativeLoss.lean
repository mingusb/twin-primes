import RelativeFixed

namespace GapTwo.Moments
open Strip Filter Finset Real Classical
open ArithmeticFunction hiding log
open scoped Topology
noncomputable section

theorem relative_head (n : ℕ) {c : ℝ} (v : 0 ≤ c) : ∀ᶠ X : ℕ in atTop,
    (∑ i ∈ range n, charged (c/Drift.scale X) X i) ≤
      4.04*(exp (c/2) - 1)^2*forecast X := by
  have u : ∀ᶠ X : ℕ in atTop, ∀ i ∈ range n,
      ((Tail.few X (i+2)).card:ℝ) ≤
        4.04 / (i+1).factorial * forecast X * Drift.scale X^(i+1) :=
    (eventually_all_finset _).mpr (fun i _ => Ford.relative (i+1))
  filter_upwards [u, Drift.scale_limit.eventually (eventually_gt_atTop 0)] with X h l
  have z : 0 ≤ forecast X := by have z := positive_c₂;unfold forecast;positivity
  have g (i : ℕ) (m : i ∈ range n) : charged (c/Drift.scale X) X i ≤
      4.04 * forecast X * weight c i := by
    have t : Thin.exactCount X (i+2) ⊆ Tail.few X (i+2) :=
      fun _ a => mem_filter.mpr ⟨(mem_filter.mp a).1,(mem_filter.mp a).2.le⟩
    refine (mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (card_le_card t)).trans
      (h i m)) (kernel_ge (div_nonneg v l.le) i)).trans_eq ?_
    rw [weight,kernel,kernel,div_right_comm c (Drift.scale X) 2,
      div_pow c (Drift.scale X),div_pow (c/2) (Drift.scale X)]
    field_simp
  refine (sum_le_sum g).trans ?_
  rw [←Finset.mul_sum,mul_right_comm (4.04:ℝ) ((exp (c/2) - 1)^2)]
  exact mul_le_mul_of_nonneg_left (cap v n) (by positivity)

theorem relative_loss {c ε : ℝ} (v : 0 ≤ c) (e : 0 < ε) :
    ∀ᶠ X : ℕ in atTop,
      loss (c/Drift.scale X) X ≤ (4.04*(exp (c/2) - 1)^2+ε) * forecast X := by
  let B := 5.6014 * exp (2*c) + 1
  have t := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_const B
  rw [zero_mul] at t
  have d := positive_c₂
  obtain ⟨n,p⟩ := (t.eventually (gt_mem_nhds (show 0 < ε*(2*c₂) by positivity))).exists
  filter_upwards [relative_head n v,Tilt.critical (show 0 ≤ 2*c by positivity) zero_lt_one,
    Drift.scale_limit.eventually (eventually_gt_atTop 0)] with X h g l
  have z : 0 ≤ forecast X := by have z := positive_c₂;unfold forecast;positivity
  rw [mul_div_assoc] at g
  rw [add_mul]
  refine (part (div_nonneg v l.le) X n).trans (add_le_add h ?_)
  refine (mul_le_mul_of_nonneg_left g (by positivity : 0 ≤ (1/2:ℝ)^n)).trans ?_
  rw [←mul_assoc]
  rw [show forecast X = 2*c₂*Sharp.size X by unfold forecast Sharp.size;ring,←mul_assoc ε]
  exact mul_le_mul_of_nonneg_right p.le (by unfold Sharp.size; positivity)

theorem relative_numeric : 4.04 * (exp ((1/2)/2) - 1)^2 + 0.00005 ≤ 0.326 := by
  have t : exp ((1/2)/2)^4 ≤ 2.7182818286 := by
    rw [←Real.exp_nat_mul,show ((4:ℕ):ℝ)*((1/2)/2) = 1 by norm_num]
    exact Real.exp_one_lt_d9.le
  have h : exp ((1/2)/2) ≤ 1.28404 := by
    by_contra! g
    have y := pow_lt_pow_left₀ g (by norm_num) (show (4:ℕ) ≠ 0 by decide)
    linarith only [t,y]
  have p := Real.one_le_exp (by norm_num : (0:ℝ) ≤ (1/2)/2)
  nlinarith


theorem directly : ∀ᶠ X : ℕ in atTop,
    ((Soft.twins X).card:ℝ) - 0.326 * forecast X ≤ margin X ∧
    margin X ≤ ((Soft.twins X).card:ℝ) - hurdle X := by
  filter_upwards [relative_loss (show (0:ℝ) ≤ 1/2 by norm_num)
    (by norm_num : (0:ℝ) < 0.00005),test,eventually_gt_atTop 1]
    with X h t l
  refine ⟨?_,t.2.1⟩
  rw [margin,identity,ratioRate,←div_div]
  exact sub_le_sub_left (h.trans (mul_le_mul_of_nonneg_right relative_numeric
    (Moving.positive l).le)) _

theorem if_failure (h : ¬ arbitrarily passes) :
    ∀ᶠ X : ℕ in atTop, ((Soft.twins X).card:ℝ) ≤ 0.326 * forecast X := by
  filter_upwards [directly,denial.mp h] with X a b
  exact sub_nonpos.mp (a.1.trans b)

#print axioms relative_loss
#print axioms directly
#print axioms if_failure
end
end GapTwo.Moments
