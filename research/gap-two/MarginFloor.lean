import MarginSeries

namespace GapTwo.Moments
open Strip Filter Finset Real Classical
open ArithmeticFunction hiding log
open scoped Topology
noncomputable section

theorem main_term (n : ℕ) {c : ℝ} (v : 0 ≤ c) : ∀ᶠ X : ℕ in atTop,
    (∑ i ∈ range n, charged (c/Drift.scale X) X i) ≤
      5.6*(exp (c/2) - 1)^2*Sharp.size X := by
  have u : ∀ᶠ X : ℕ in atTop, ∀ i ∈ range n,
      ((Tail.few X (i+2)).card:ℝ) ≤
        5.6 / (i+1).factorial * Sharp.size X * Drift.scale X^(i+1) :=
    (eventually_all_finset _).mpr (fun i _ => Ford.fixed (i+1))
  filter_upwards [u, Drift.scale_limit.eventually (eventually_gt_atTop 0)] with X h l
  have z : 0 ≤ Sharp.size X := by unfold Sharp.size;positivity
  have g (i : ℕ) (m : i ∈ range n) : charged (c/Drift.scale X) X i ≤
      5.6 * Sharp.size X * weight c i := by
    have t : Thin.exactCount X (i+2) ⊆ Tail.few X (i+2) :=
      fun _ a => mem_filter.mpr ⟨(mem_filter.mp a).1,(mem_filter.mp a).2.le⟩
    refine (mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (card_le_card t)).trans
      (h i m)) (kernel_ge (div_nonneg v l.le) i)).trans_eq ?_
    rw [weight,kernel,kernel,div_right_comm c (Drift.scale X) 2,
      div_pow c (Drift.scale X),div_pow (c/2) (Drift.scale X)]
    field_simp
  refine (sum_le_sum g).trans ?_
  rw [←Finset.mul_sum,mul_right_comm (5.6:ℝ) ((exp (c/2) - 1)^2)]
  exact mul_le_mul_of_nonneg_left (cap v n) (by positivity)

theorem full_loss {c ε : ℝ} (v : 0 ≤ c) (e : 0 < ε) :
    ∀ᶠ X : ℕ in atTop,
      loss (c/Drift.scale X) X ≤ (5.6*(exp (c/2) - 1)^2+ε) * Sharp.size X := by
  let B := 5.6014 * exp (2*c) + 1
  have t := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_const B
  rw [zero_mul] at t
  obtain ⟨n,p⟩ := (t.eventually (gt_mem_nhds e)).exists
  filter_upwards [main_term n v,Tilt.critical (show 0 ≤ 2*c by positivity) zero_lt_one,
    Drift.scale_limit.eventually (eventually_gt_atTop 0)] with X h g l
  have z : 0 ≤ Sharp.size X := by unfold Sharp.size;positivity
  rw [mul_div_assoc] at g
  rw [add_mul]
  refine (part (div_nonneg v l.le) X n).trans (add_le_add h ?_)
  refine (mul_le_mul_of_nonneg_left g (by positivity : 0 ≤ (1/2:ℝ)^n)).trans ?_
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right p.le z

theorem numeric : 5.6 * (exp ((1/2)/2) - 1)^2 + 0.0001 ≤ 0.452 := by
  have t : exp ((1/2)/2)^4 ≤ 2.7182818286 := by
    rw [←Real.exp_nat_mul,show ((4:ℕ):ℝ)*((1/2)/2) = 1 by norm_num]
    exact Real.exp_one_lt_d9.le
  have h : exp ((1/2)/2) ≤ 1.28404 := by
    by_contra! g
    have y := pow_lt_pow_left₀ g (by norm_num) (show (4:ℕ) ≠ 0 by decide)
    linarith only [t,y]
  have p := Real.one_le_exp (by norm_num : (0:ℝ) ≤ (1/2)/2)
  nlinarith

theorem interval : ∀ᶠ X : ℕ in atTop,
    ((Soft.twins X).card:ℝ) - 0.452 * Sharp.size X ≤ margin X ∧
      margin X ≤ ((Soft.twins X).card:ℝ) := by
  filter_upwards [full_loss (show (0:ℝ) ≤ 1/2 by norm_num)
    (by norm_num : (0:ℝ) < 0.0001),Drift.scale_limit.eventually (eventually_gt_atTop 0)]
    with X h l
  have p : 0 ≤ ratioRate X := by unfold ratioRate;positivity
  refine ⟨?_,(double p X).1⟩
  rw [margin,identity,ratioRate,←div_div]
  exact sub_le_sub_left (h.trans (mul_le_mul_of_nonneg_right numeric (by unfold Sharp.size; positivity))) _

theorem failure_forces (h : ¬ arbitrarily passes) :
    ∀ᶠ X : ℕ in atTop, ((Soft.twins X).card:ℝ) ≤ 0.452 * Sharp.size X := by
  filter_upwards [interval,denial.mp h] with X a b
  exact sub_nonpos.mp (a.1.trans b)

#print axioms full_loss
#print axioms interval
#print axioms failure_forces
end
end GapTwo.Moments
