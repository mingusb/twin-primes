module
public import WheelLogSeries

@[expose] public section


namespace PrimeWindows.Brun.Pole.Gu
open Real Set MeasureTheory Finset Filter Topology
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 4600

namespace Wheel

def corr (x : ℝ) := x*(exp x+1)/(2*(exp x-1))

theorem corr_lb {x : ℝ} (hx : 0 < x) : 1 ≤ corr x := by
  let f : ℝ → ℝ := fun t => (t-2)*exp t + (t+2)
  have d (t : ℝ) : HasDerivAt f (1*exp t + (t-2)*exp t + 1) t :=
    (((hasDerivAt_id' t).sub_const _).mul (Real.hasDerivAt_exp t)).add
      ((hasDerivAt_id' t).add_const _)
  have rise : Monotone f := by
    refine monotone_of_deriv_nonneg (fun t => (d t).differentiableAt) fun t => ?_
    rw [(d t).deriv]
    have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-t)) (exp_pos t).le
    rw [← exp_add,neg_add_cancel,exp_zero] at h
    linarith
  have t := rise hx.le
  simp only [f,exp_zero] at t
  have w := Real.one_lt_exp_iff.mpr hx
  unfold corr
  rw [le_div_iff₀ (by linarith : 0 < 2*(exp x-1))]
  linarith

theorem corr_ub {x : ℝ} (hx : 0 < x) : corr x ≤ 1+x^2/12 := by
  have h := Real.sum_le_exp_of_nonneg hx.le 6
  norm_num [sum_range_succ,Nat.factorial] at h
  have p : 0 ≤ x^2-6*x+12 := by nlinarith [sq_nonneg (x-3)]
  have a := mul_le_mul_of_nonneg_right h p
  have b : 0 ≤ x^5*(x^2-x+2) := mul_nonneg (by positivity)
    (by nlinarith [sq_nonneg (x-1/2)])
  have w := Real.one_lt_exp_iff.mpr hx
  unfold corr
  rw [div_le_iff₀ (by linarith : 0 < 2*(exp x-1))]
  linarith only [a,b]

theorem odd_series {x : ℝ} (hx : 0 < x) :
    hsum 2 x = (log 2-log x + log (corr x))/2 := by
  have p := exp_pos x
  have d := sub_pos.mpr (Real.one_lt_exp_iff.mpr hx)
  have a : 1-exp (-x) = (exp x-1)/exp x := by rw [exp_neg]; field_simp
  have b : 1-exp (-(2*x)) = (exp x-1)*(exp x+1)/(exp x)^2 := by
    rw [exp_neg,two_mul,exp_add]
    field_simp
    ring
  have s := remove_factor (M:=1) Nat.prime_two (by decide) hx
  rw [one_mul,Nat.cast_ofNat,unitSum hx,unitSum (by positivity : 0 < 2*x),a,b] at s
  rw [s,corr,Real.log_div d.ne' p.ne',Real.log_div (by positivity) (by positivity),
    Real.log_div (by positivity) (by positivity),Real.log_mul d.ne' (by positivity),
    Real.log_mul hx.ne' (by positivity),Real.log_mul (by norm_num : (2:ℝ) ≠ 0) d.ne',
    Real.log_pow]
  push_cast
  ring

theorem odd_error {x : ℝ} (hx : 0 < x) :
    0 ≤ hsum 2 x - (log 2-log x)/2 ∧
    hsum 2 x - (log 2-log x)/2 ≤ x^2/24 := by
  have h := corr_lb hx
  have v := Real.log_le_sub_one_of_pos (show 0 < corr x by linarith)
  rw [odd_series hx]
  constructor <;> linarith only [v,Real.log_nonneg h,corr_ub hx]

end Wheel

end
end PrimeWindows.Brun.Pole.Gu
