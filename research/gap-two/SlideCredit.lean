import SlideRosser

namespace GapTwo.Slide
open Strip Strip.Survivor Finset Filter Real Classical
open ArithmeticFunction hiding log
open scoped Topology
open Strip.Survivor.Ordinary
open Strip.Triple (Y yp yl y_top)
open Wu2004MeanValue MathlibNt.SieveTheory.LinearSieve
open GapTwo.Screen
open GapTwo.Linear (rad baseSet kept)
open Strip.Triple (atLog)
open GapTwo.Quartic
open MathlibNt.SieveTheory.BombieriVinogradov
open MathlibNt.SieveTheory.LiuWeight AnalyticNumberTheory.LargeSieve.PanPrincipal
open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne
open MathlibNt.SieveTheory.SwitchingPrinciple
open GapTwo.Linear (expected payoff depthAt weights)
noncomputable section

variable {a s δ : ℝ}

def gain (a : ℝ) := 4*log (1+a/2)

theorem band_gain (p : 0 < a) (h : a ≤ 1) :
    1.62186*a < gain a ∧ gain a ≤ 2*a := by
  rw [gain]
  constructor
  · rw [show 1+a/2=(4+a)/2-1 by ring]
    exact log_chord p h
  linarith only [Real.log_le_sub_one_of_pos (by positivity : 0 < 1+a/2)]

theorem log_pay (p : 0 < a) (d : 0 < δ) (l : δ ≤ 1/100)
    (t : 2+(1/2-δ)*a ≤ s) :
    gain a - 4*δ*a ≤ 4 * log (s-1) := by
  have z : 1 ≤ s-1 := by
    linarith only [t,mul_pos (by linarith : 0 < 1/2-δ) p]
  have u := zero_lt_one.trans_le z
  have h := Real.log_le_sub_one_of_pos (div_pos (by positivity : 0 < 1+a/2) u)
  rw [Real.log_div (by positivity) u.ne'] at h
  have y : (1+a/2)/(s-1) ≤ δ*a+1 := by
    rw [div_le_iff₀ u]
    linarith only [t,mul_le_mul_of_nonneg_left z (mul_pos d p).le]
  rw [gain]
  linarith only [h,y]

theorem stage_pay (p : 0 < a) (h : a ≤ 1) (d : 0 < δ) (l : δ ≤ 1/100)
    (t : 2+(1/2-δ)*a ≤ s) (b : s ≤ (4+a)/2) :
    exp eulerMascheroniConstant * (gain a-4*δ*a) ≤ (4+a)*jr1965f s := by
  have e := exp_pos eulerMascheroniConstant
  have u : 2 ≤ s := by linarith only [t,mul_pos (by linarith : 0 < 1/2-δ) p]
  rw [first_interval u (by linarith only [h,b]),←mul_div_assoc,le_div_iff₀ (by linarith : 0 < s)]
  have g := Real.log_nonneg (by linarith : 1 ≤ s-1)
  linarith only [mul_le_mul_of_nonneg_right (log_pay p d l t)
    (by positivity : 0 ≤ exp eulerMascheroniConstant*s),
    mul_le_mul_of_nonneg_right b (mul_nonneg e.le g)]

theorem rebate (p : 0 < a) (h : a ≤ 1) (d : 0 < δ) (l : δ ≤ 1/100)
    (t : 2+(1/2-δ)*a ≤ s) (b : s ≤ (4+a)/2)
    {w : ℝ} (e : w ≤ exp eulerMascheroniConstant*δ*a) :
    exp eulerMascheroniConstant*(gain a-9*δ*a) ≤ (4+a)*(jr1965f s-w) := by
  have y := exp_pos eulerMascheroniConstant
  linarith only [stage_pay p h d l t b,mul_le_mul_of_nonneg_left e
    (by positivity : 0 ≤ 4+a),mul_le_mul_of_nonneg_left h
      (by positivity : 0 ≤ exp eulerMascheroniConstant*δ*a)]

#print axioms band_gain
#print axioms log_pay
#print axioms stage_pay
#print axioms rebate
end
end GapTwo.Slide
