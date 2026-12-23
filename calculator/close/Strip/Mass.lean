import Strip.Region
import MathlibNt.SieveTheory.Arithmetic.MertensTheorem
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! A weighted Mertens sum for the shorter factor. The interval for the
larger factor has length X/m and its lower end exceeds X/m. -/
namespace Strip
open Real Finset Filter Set MeasureTheory
open MathlibNt.SieveTheory.MertensTheorem
open scoped Topology
noncomputable section

def kernel (x : ℝ) := 1 / (1-x)
def price (b : ℝ) := log (b*(1-a)/(a*(1-b)))
def weight (X m : ℕ) := kernel (log m/log X) / m
def total (X : ℕ) (b : ℝ) := ∑ m ∈ factors X b, weight X m

theorem p_a : 0 < a := by norm_num [a]
theorem a_lt : a < 1/2 := by norm_num [a]
theorem half_price : price (1/2) = log (101/99) := by norm_num [price,a]

theorem integral_value {b : ℝ} (ab : a < b) (hb : b < 1) :
    (∫ x in a..b, kernel x / x) = price b := by
  let f (x : ℝ) := log x - log (1-x)
  have p := p_a
  have q := p.trans ab
  have k := sub_pos.mpr hb
  have j := sub_pos.mpr (ab.trans hb)
  have h (x : ℝ) (hx : x ∈ uIcc a b) : 0 < x ∧ 0 < 1-x := by
    rw [uIcc_of_le ab.le] at hx
    exact ⟨p.trans_le hx.1,sub_pos.mpr (hx.2.trans_lt hb)⟩
  have der (x : ℝ) (hx : x ∈ uIcc a b) : HasDerivAt f (kernel x / x) x := by
    obtain ⟨xp,xq⟩ := h x hx
    have d := ((hasDerivAt_id' x).const_sub 1).log xq.ne'
    have e : kernel x / x = 1/x - -1/(1-x) := by
      unfold kernel
      field_simp
      ring
    rw [e]
    exact ((hasDerivAt_id' x).log xp.ne').sub d
  have ct : ContinuousOn (fun x => kernel x/x) (uIcc a b) := by
    intro x hx
    obtain ⟨xp,xq⟩ := h x hx
    apply ContinuousAt.continuousWithinAt
    unfold kernel
    fun_prop (disch := positivity)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt der ct.intervalIntegrable]
  unfold f price
  rw [Real.log_div (by positivity) (by positivity),Real.log_mul q.ne' j.ne',Real.log_mul p.ne' k.ne']
  ring

theorem total_limit {b : ℝ} (ab : a < b) (hb : b < 1) :
    Tendsto (fun X => total X b) atTop (𝓝 (price b)) := by
  have ct : ContinuousOn kernel (Set.Icc a b) := by
    intro x h
    have z := sub_pos.mpr (h.2.trans_lt hb)
    apply ContinuousAt.continuousWithinAt
    unfold kernel
    fun_prop (disch := positivity)
  rw [←integral_value ab hb]
  exact tendsto_weightedPrimeReciprocalLogSum p_a ab ct

theorem right_price : ContinuousAt price (1/2) := by
  unfold price a
  fun_prop (disch := norm_num)

theorem weight_identity {X m : ℕ} (hX : 1 < X) (hm : 0 < m) :
    (X:ℝ)/m/log ((X:ℝ)/m) = (X:ℝ)/log X * weight X m := by
  have px : 1 < (X:ℝ) := by exact_mod_cast hX
  have pm : (0:ℝ) < m := by exact_mod_cast hm
  have lp := Real.log_pos px
  unfold weight kernel
  rw [Real.log_div (by positivity) pm.ne',
    show 1-log m/log X = (log X - log m)/log X by rw [sub_div,div_self lp.ne'],
    one_div,inv_div]
  by_cases h : log X - log m = 0
  · simp [h]
  field_simp

#print axioms total_limit
end
end Strip
