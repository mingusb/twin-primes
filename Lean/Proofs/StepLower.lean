module
public import StepUpper

@[expose] public section


namespace Calculator.SieveWindow
open Real Set MeasureTheory
noncomputable section


theorem gi {r a b : ℝ} (pr : 0 < r) (ha : 1/2 ≤ a) (hb : b < 1)
    (hab : a ≤ b) (ra : 2 ≤ r*a) : IntervalIntegrable (g r) volume a b := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hab]
  intro w hw
  have rw' := ra.trans (mul_le_mul_of_nonneg_left hw.1 pr.le)
  have h₁ := ha.trans hw.1
  have h₂ := hw.2.trans_lt hb
  apply ContinuousAt.continuousWithinAt
  unfold g
  fun_prop (disch := first | positivity | linarith)

theorem chord {r a b w : ℝ} (pr : 0 < r) (ra : 2 ≤ r*a) (hab : a < b) (hw : w ∈ Icc a b) :
    let A := log (r*a-1)
    let B := log (r*b-1)
    let k := (B-A)/(b-a)
    let x := (A+B)/2+k*(w-(a+b)/2)
    0 ≤ k ∧ 0 ≤ x ∧ x ≤ log (r*w-1) := by
  intro A B k x
  have pw := ra.trans (mul_le_mul_of_nonneg_left hw.1 pr.le)
  have pb := pw.trans (mul_le_mul_of_nonneg_left hw.2 pr.le)
  have wp : 0 < r*w-1 := by linarith
  have pa : 0 < r*a-1 := by linarith
  have p : 0 < b-a := by linarith
  have ab : A ≤ B := Real.log_le_log pa (by nlinarith)
  have hk : 0 ≤ k := div_nonneg (sub_nonneg.mpr ab) p.le
  have e : x*(b-a) = (b-w)*A+(w-a)*B := by
    unfold x k
    field_simp
    ring
  have ha : 0 ≤ A := Real.log_nonneg (by linarith)
  refine ⟨hk, (mul_nonneg_iff_of_pos_right p).mp ?_, (mul_le_mul_iff_left₀ p).mp ?_⟩
  · rw [e]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr hw.2) ha)
      (mul_nonneg (sub_nonneg.mpr hw.1) (ha.trans ab))
  rw [e]
  refine (add_le_add (mul_le_mul_of_nonneg_left (log_line pa wp) (sub_nonneg.mpr hw.2))
    (mul_le_mul_of_nonneg_left (log_line (y:=r*b-1) (by linarith) wp)
      (sub_nonneg.mpr hw.1))).trans (le_of_eq ?_)
  field_simp
  ring

theorem tangent {w m : ℝ} (pw : 0 < w*(1-w)) (pm : 0 < m*(1-m)) :
    1/(m*(1-m)) + (2*m-1)*(w-m)/(m*(1-m))^2 ≤ 1/(w*(1-w)) := by
  let Q := w*(1-w)
  let M := m*(1-m)
  have e : 1/Q - (1/M + (2*m-1)*(w-m)/M^2) =
      ((M-Q)^2+Q*(w-m)^2)/(Q*M^2) := by
    change 0 < M at pm
    change 0 < Q at pw
    field_simp
    unfold Q M
    ring
  apply sub_nonneg.mp
  rw [e]
  change 0 < M at pm
  change 0 < Q at pw
  positivity

theorem lower {r a b : ℝ} (pr : 0 < r) (ha : 1/2 ≤ a) (hb : b < 1)
    (hab : a < b) (ra : 2 ≤ r*a) :
    (b-a)*((log (r*a-1)+log (r*b-1))/2/(((a+b)/2)*(1-(a+b)/2))) ≤
      ∫ w in a..b, g r w := by
  let c := (log (r*a-1)+log (r*b-1))/2
  let k := (log (r*b-1)-log (r*a-1))/(b-a)
  let m := (a+b)/2
  let M := m*(1-m)
  let d := (2*m-1)/M^2
  have hm : 1/2 ≤ m := by unfold m; linarith
  have pm : 0 < M := mul_pos (by linarith) (by unfold m; linarith)
  have hd : 0 ≤ d := div_nonneg (by linarith) (sq_nonneg _)
  change (b-a)*(c/M) ≤ _
  rw [← line a b (c/M) (k/M+c*d)]
  refine intervalIntegral.integral_mono_on hab.le (Continuous.intervalIntegrable (by fun_prop) _ _)
    (gi pr ha hb hab.le ra) ?_
  intro w hw
  have qp : 0 < w*(1-w) := mul_pos (by linarith [hw.1]) (by linarith [hw.2])
  obtain ⟨hk,hx,h⟩ := chord pr ra hab hw
  change 0 ≤ k at hk
  change 0 ≤ c+k*(w-m) at hx
  change c+k*(w-m) ≤ log (r*w-1) at h
  change c/M+(k/M+c*d)*(w-m) ≤ _
  calc
    _ ≤ c/M+(k/M+c*d)*(w-m)+k*d*(w-m)^2 := le_add_of_nonneg_right (by positivity)
    _ = (c+k*(w-m))*(1/M+(2*m-1)*(w-m)/M^2) := by unfold d; ring
    _ ≤ (c+k*(w-m))*(1/(w*(1-w))) := mul_le_mul_of_nonneg_left (tangent qp pm) hx
    _ ≤ g r w := by rw [← div_eq_mul_one_div]; exact div_le_div_of_nonneg_right h qp.le
