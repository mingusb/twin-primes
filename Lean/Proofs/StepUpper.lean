module
public import StepIntegral

@[expose] public section


namespace Calculator.SieveWindow
open Real Set MeasureTheory
noncomputable section


theorem line (a b c d : ℝ) : (∫ w in a..b, c+d*(w-(a+b)/2)) = (b-a)*c := by
  let F := fun w => c*w+d*((w-(a+b)/2)^2)/2
  have der (w : ℝ) (_hw : w ∈ uIcc a b) : HasDerivAt F (c+d*(w-(a+b)/2)) w := by
    have h := hasDerivAt_id' w
    convert (h.const_mul c).add (((((h.sub_const ((a+b)/2)).pow 2)).const_mul d).div_const 2)
      using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt der (Continuous.intervalIntegrable
    (by fun_prop) _ _)]
  unfold F
  ring

theorem fi {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) : IntervalIntegrable f volume a b := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hab]
  intro w hw
  have hw' : 2 ≤ w := ha.trans hw.1
  apply ContinuousAt.continuousWithinAt
  unfold f
  fun_prop (disch := linarith)

theorem log_line {y x : ℝ} (py : 0 < y) (px : 0 < x) :
    log y ≤ log x + (y-x)/x := by
  have h := log_le_sub_one_of_pos (div_pos py px)
  rw [log_div py.ne' px.ne'] at h
  rw [sub_div,div_self px.ne']
  linarith

theorem upper {a b : ℝ} (ha : 2 ≤ a) (hb : b ≤ 3) (hab : a ≤ b) :
    (∫ w in a..b, f w) ≤ (b-a)*f ((a+b)/2) := by
  let m := (a+b)/2
  let D := (1/(m-1)-f m)/m
  have pm : 0 < m := by unfold m; linarith
  have qm : 0 < m-1 := by unfold m; linarith
  have lm : log (m-1) ≤ 1 := (log_le_sub_one_of_pos qm).trans (by unfold m; linarith)
  have d : 0 ≤ D := by
    apply div_nonneg _ pm.le
    apply sub_nonneg.mpr
    unfold f
    apply (div_le_div_iff₀ pm qm).mpr
    nlinarith
  rw [← line a b (f ((a+b)/2)) D]
  refine intervalIntegral.integral_mono_on hab (fi ha hab)
    (Continuous.intervalIntegrable (by fun_prop) _ _) ?_
  intro w hw
  change f w ≤ f m+D*(w-m)
  have pw : 0 < w := by linarith [hw.1]
  have h := log_line (y:=w-1) (by linarith [hw.1]) qm
  refine (div_le_iff₀ pw).mpr (h.trans ?_)
  have e : (f m+D*(w-m))*w = log (m-1)+(w-1-(m-1))/(m-1)+D*(w-m)^2 := by
    unfold D f
    field_simp
    ring
  rw [e]
  exact le_add_of_nonneg_right (mul_nonneg d (sq_nonneg _))
