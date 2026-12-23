import ChenIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! The two removal costs and the mass of the close strip. -/
namespace Calculator.ChenBridge.Costs
open Set Real MeasureTheory
noncomputable section

theorem linear {x y a b : ℝ} (px : 0 < x) (xy : x ≤ y)
    (pb : 0 ≤ b) (py : b*y < a) :
    (∫ t in x..y, 4/(t*(a-b*t))) =
      4/a * Real.log (y*(a-b*x)/(x*(a-b*y))) := by
  let f (t : ℝ) := 4/a * (Real.log t - Real.log (a-b*t))
  have hy := px.trans_le xy
  have ha := lt_of_le_of_lt (mul_nonneg pb hy.le) py
  have h (t : ℝ) (ht : t ∈ uIcc x y) : 0 < t ∧ 0 < a-b*t := by
    rw [uIcc_of_le xy] at ht
    exact ⟨px.trans_le ht.1,sub_pos.mpr ((mul_le_mul_of_nonneg_left ht.2 pb).trans_lt py)⟩
  have der (t : ℝ) (ht : t ∈ uIcc x y) : HasDerivAt f (4/(t*(a-b*t))) t := by
    obtain ⟨p,q⟩ := h t ht
    have d := (((hasDerivAt_id' t).const_mul b).const_sub a).log q.ne'
    convert ((((hasDerivAt_id' t).log p.ne').sub d).const_mul (4/a)) using 1
    simp only [mul_one]
    generalize e : a-b*t = r at q ⊢
    field_simp
    nlinarith
  have ct : ContinuousOn (fun t => 4/(t*(a-b*t))) (uIcc x y) := by
    intro t ht
    obtain ⟨p,q⟩ := h t ht
    apply ContinuousAt.continuousWithinAt
    fun_prop (disch := positivity)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt der ct.intervalIntegrable]
  have e := sub_pos.mpr ((mul_le_mul_of_nonneg_left xy pb).trans_lt py)
  have g := sub_pos.mpr py
  unfold f
  rw [Real.log_div (by positivity) (by positivity),Real.log_mul hy.ne' e.ne',
    Real.log_mul px.ne' g.ne']
  ring

def closeMass : ℝ := ∫ t in (99:ℝ)/200..1/2, 4/(t*(1-t))
def removalMass : ℝ :=
  (∫ t in (1:ℝ)/7..1/4, 4/(t*(1-t))) +
  (∫ t in (1:ℝ)/4..3/11, 4/(t*(2-5*t)))

theorem close_value : closeMass = 4*Real.log (101/99) := by
  have h := linear (x:=99/200) (y:=1/2) (a:=1) (b:=1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num [closeMass] at h ⊢
  exact h

theorem removal_value : removalMass = 4*Real.log 2 + 2*Real.log (9/7) := by
  have h := linear (x:=1/7) (y:=1/4) (a:=1) (b:=1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have k := linear (x:=1/4) (y:=3/11) (a:=2) (b:=5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num [removalMass] at h k ⊢
  rw [h,k]

#print axioms close_value
#print axioms removal_value
end
end Calculator.ChenBridge.Costs
