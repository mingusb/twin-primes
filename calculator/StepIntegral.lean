import ChenLogs

namespace Calculator.SieveWindow
open Real Set MeasureTheory
noncomputable section


def f (w : ℝ) := log (w-1)/w
def g (r w : ℝ) := log (r*w-1)/(w*(1-w))
def q (s r u : ℝ) := log (r*u)*log (1/(s*u))/u^2

/-- In the range used in the table, Ibarra's maximum is constant. -/
theorem multiplier {s r u : ℝ} (hs : 13/5 ≤ s)
    (hu : u ∈ Icc (1/r) (1/s)) : max (4/7) (u/(2-2*u-1/s)) = 4/7 := by
  have su : 1/s ≤ 5/13 := (div_le_iff₀ (by linarith : 0 < s)).mpr (by linarith)
  apply max_eq_left
  rw [div_le_iff₀ (by linarith [hu.2] : 0 < 2-2*u-1/s)]
  linarith [hu.2]

theorem last {s r : ℝ} (hs : 0 < s) (hr : s ≤ r) :
    (∫ u in 1/r..1/s, q s r u) = (r+s)*log (r/s)-2*(r-s) := by
  have hp := hs.trans_le hr
  have le : 1/r ≤ 1/s := one_div_le_one_div_of_le hs hr
  let F := fun u : ℝ => ((log (r*u))*(log (s*u)) + log (r*u) + log (s*u) + 2)/u
  have pos (u : ℝ) (hu : u ∈ uIcc (1/r) (1/s)) : 0 < u := by
    rw [uIcc_of_le le] at hu
    exact lt_of_lt_of_le (by positivity) hu.1
  have der (u : ℝ) (hu : u ∈ uIcc (1/r) (1/s)) : HasDerivAt F (q s r u) u := by
    have pu := pos u hu
    have a := ((hasDerivAt_id' u).const_mul r).log (by positivity)
    have b := ((hasDerivAt_id' u).const_mul s).log (by positivity)
    convert (((((a.mul b).add a).add b).add_const 2).div (hasDerivAt_id' u) pu.ne') using 1
    simp only [q,one_div,Real.log_inv,Pi.add_apply,Pi.mul_apply]
    field_simp
    ring
  have ct : ContinuousOn (q s r) (uIcc (1/r) (1/s)) := by
    intro u hu
    have pu := pos u hu
    apply ContinuousAt.continuousWithinAt
    unfold q
    fun_prop (disch := positivity)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt der ct.intervalIntegrable]
  unfold F
  rw [← mul_div_assoc,← mul_div_assoc,← mul_div_assoc,← mul_div_assoc]
  simp only [mul_one, div_self hs.ne', div_self hp.ne', log_one, log_div hs.ne' hp.ne',
    log_div hp.ne' hs.ne']
  field_simp
  ring
