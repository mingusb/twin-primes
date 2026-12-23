import ProfileLower

namespace GapTwo.Profile
open Strip Strip.Survivor Finset Filter Real Classical
open GapTwo.Chen GapTwo.Moments GapTwo.Lift
open ArithmeticFunction hiding log
open scoped Topology
noncomputable section

/-- The logarithmic cut is deliberately a little stronger than
L². This pays for integer rounding even at the limiting price. -/
theorem extra {C : ℝ} (p : 0 < C) :
    ∀ᶠ X : ℕ in atTop, C * Drift.scale X ^ 2 ≤ (2:ℝ)^depth X := by
  filter_upwards [(Real.tendsto_log_atTop.comp Drift.scale_limit).eventually
    (eventually_ge_atTop (2*log C)),Drift.scale_limit.eventually (eventually_gt_atTop 1)] with X u h
  have g : 4 * log (Drift.scale X) ≤ depth X := Nat.le_ceil _
  have a : 0 ≤ (depth X:ℝ) := by positivity
  change 2 * log C ≤ log (Drift.scale X) at u
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_mul p.ne' (by positivity),Real.log_pow,Real.log_pow]
  norm_num
  linarith only [g,u,a,mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le a]

theorem longer : Tendsto (fun X => resolution X / Drift.scale X) atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [hurdle_gt_power (s:=0) (A:=|b|+1) (by norm_num) (by positivity),
    Drift.scale_limit.eventually (eventually_gt_atTop 0),eventually_gt_atTop 1] with X h w x
  rw [Real.rpow_zero,mul_one] at h
  refine (le_trans (le_abs_self b) (show |b| ≤ hurdle X by linarith only [h])).trans ?_
  rw [resolution,div_div,←sq]
  exact div_le_div_of_nonneg_left (Moving.positive x).le (by positivity)
    (by linarith only [sq_nonneg (Drift.scale X)])

theorem reserve_tail {a c : ℝ} (p : 0 < a) (h : 0 < c) (m : ℕ) :
    ∀ᶠ X : ℕ in atTop, ∀ R ⊆ primes X,
    a + (∑ q ∈ R, charge m (a/Drift.scale X) (carry X q)) <
      c * (resolution X / Drift.scale X) := by
  let B := 4.04 * exp (2*a) + 1
  have u : 0 < B := by unfold B;positivity
  filter_upwards [mass_relative (by positivity : (0:ℝ) ≤ 2*a) zero_lt_one,
    Drift.scale_limit.eventually (eventually_gt_atTop (2*a)),eventually_gt_atTop 1,
    extra (by positivity : 0 < 2*B/c),longer.eventually (eventually_gt_atTop (2*a/c))]
    with X g l x e f
  intro R v
  have s : 0 < Drift.scale X := by linarith
  have b : 2*(a/Drift.scale X) ≤ 1 := by rw [←mul_div_assoc,div_le_one s];exact l.le
  have q := (late_labels (by positivity) b m X v)
  rw [←mul_div_assoc] at q
  have t := Moving.positive x
  have w : (∑ z ∈ R, charge m (a/Drift.scale X) (carry X z)) ≤
      c/2 * (resolution X / Drift.scale X) := by
    refine q.trans ((div_le_div_of_nonneg_right g (by positivity)).trans ?_)
    refine (div_le_div_of_nonneg_left (show 0 ≤ B * forecast X by positivity)
      (by positivity : 0 < 2*B/c*Drift.scale X^2) e).trans_eq ?_
    rw [resolution]
    change (B * forecast X) / _ = _
    field_simp
  linarith only [w,(div_lt_iff₀ h).mp f]

#print axioms extra
#print axioms longer
#print axioms reserve_tail
end
end GapTwo.Profile
