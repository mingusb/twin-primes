import ProfileDepth

namespace GapTwo.Profile
open Strip Strip.Survivor Finset Filter Real Classical
open GapTwo.Chen GapTwo.Moments GapTwo.Lift
open ArithmeticFunction hiding log
open scoped Topology
noncomputable section

def budget (X : ℕ) := forecast X * Drift.scale X ^ (depth X+2)

theorem few {δ : ℝ} (p : 0 < δ) :
    ∀ᶠ X : ℕ in atTop, budget X ≤ δ * (primes X).card := by
  have w := Ordinary.band_limit.eventually (lt_mem_nhds (show (1:ℝ)/2 < 1 by norm_num))
  filter_upwards [w,affordable (by norm_num : (0:ℝ)<1/2),eventually_gt_atTop 1,
    Drift.scale_limit.eventually (eventually_ge_atTop (8/δ))] with X q g x t
  let L := Drift.scale X
  let z := log (X:ℝ)
  have a : 0 < (X:ℝ) := by exact_mod_cast (show 0 < X by omega)
  have b : 0 < z := Real.log_pos (by exact_mod_cast x)
  have h : exp L = z := Real.exp_log b
  have s : 4 ≤ exp ((1/2)*L)*δ := by
    change 8 / δ ≤ L at t
    linarith only [(div_le_iff₀ p).mp t,p,
      mul_le_mul_of_nonneg_right (Real.add_one_le_exp ((1/2)*L)) p.le]
  have u : exp ((1/2)*L) ≤ δ*z/4 := by
    have k := mul_le_mul_of_nonneg_left s (Real.exp_pos ((1/2)*L)).le
    rw [←mul_assoc,←Real.exp_add,show (1/2)*L+(1/2)*L=L by ring,h] at k
    linarith only [k]
  have cap : forecast X * z ≤ 4*(primes X).card := by
    have e := (lt_div_iff₀ a).mp q
    change 1/2 * X < (primes X).card * z at e
    rw [show forecast X * z = 2*c₂*X/z by unfold forecast z;field_simp]
    rw [div_le_iff₀ b]
    linarith only [e,mul_le_mul_of_nonneg_right Tilt.twin a.le,a]
  refine (mul_le_mul_of_nonneg_left (g.trans u) (Moving.positive x).le).trans ?_
  linarith only [mul_le_mul_of_nonneg_left cap p.le]

theorem long : Tendsto resolution atTop atTop := by
  apply tendsto_atTop.2
  intro b
  have v := hurdle_gt_power (s:=0) (A:=|b|+1) (by norm_num) (by positivity)
  filter_upwards [v,Drift.scale_limit.eventually (eventually_ge_atTop 1),
    eventually_gt_atTop 1] with X h w x
  rw [Real.rpow_zero,mul_one] at h
  refine (le_trans (le_abs_self b) (show |b| ≤ hurdle X by linarith only [h])).trans ?_
  exact div_le_div_of_nonneg_left (Moving.positive x).le (by linarith only [w])
    (by nlinarith only [w])

theorem depth_small : ∀ᶠ X : ℕ in atTop, 4*(depth X:ℝ) ≤ Drift.scale X := by
  filter_upwards [affordable (show (0:ℝ)<1/4 by norm_num),
    (Real.tendsto_log_atTop.comp Drift.scale_limit).eventually (eventually_ge_atTop 1),
    Drift.scale_limit.eventually (eventually_gt_atTop 0)] with X a q t
  change 1 ≤ log (Drift.scale X) at q
  rw [←Real.log_le_iff_le_exp (by positivity),Real.log_pow] at a
  push_cast at a
  linarith only [a,mul_le_mul_of_nonneg_left q (show (0:ℝ) ≤ depth X by positivity),q]

#print axioms few
#print axioms long
#print axioms depth_small
end
end GapTwo.Profile
