module
public import PoleTangent

@[expose] public section


namespace PrimeWindows.Brun.Pole
open Real Set MeasureTheory
noncomputable section
set_option maxHeartbeats 2100000
set_option maxRecDepth 6000

/-- Integrating an affine minorant under the unspent part of the cubic ramp. -/
def primitiveLine (A B t : ℝ) :=
  A*t + (B/2)*t^2 + (-A/h^2)*t^3 + ((2*A/h^3-3*B/h^2)/4)*t^4 + (2*B/h^3/5)*t^5

theorem line_deriv (A B t : ℝ) :
    HasDerivAt (primitiveLine A B) ((1-cubic (t/h))*(A+B*t)) t := by
  have d := hasDerivAt_id' t
  convert ((((d.const_mul A).add ((d.pow 2).const_mul (B/2))).add
    ((d.pow 3).const_mul (-A/h^2))).add ((d.pow 4).const_mul ((2*A/h^3-3*B/h^2)/4))).add
    ((d.pow 5).const_mul (2*B/h^3/5)) using 1
  · rfl
  norm_num [cubic]
  ring

theorem center (a b : ℝ) :
    (∫ t in (0:ℝ)..h, (1-cubic (t/h))*(a+b*(t-m))) = h/2*a := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=primitiveLine (a-b*m) b)]
  · unfold primitiveLine m h
    ring
  · intro t _
    convert line_deriv (a-b*m) b t using 1
    ring
  · apply Continuous.intervalIntegrable
    unfold cubic
    fun_prop

def discounted (t : ℝ) := cut t * factor t

theorem after {t : ℝ} (ht : h ≤ t) : discounted t = factor t := by
  have w : 43.749 ≤ 43.399+t := by unfold h at ht; linarith
  rw [discounted,cut,full w,one_mul]

theorem credit : h/2*value ≤ (∫ t in (0:ℝ)..h, factor t) -
    (∫ t in (0:ℝ)..h, discounted t) := by
  have hf : IntervalIntegrable factor volume 0 h :=
    ContinuousOn.intervalIntegrable_of_Icc h0.le fcont
  have hg : IntervalIntegrable discounted volume 0 h :=
    ContinuousOn.intervalIntegrable_of_Icc h0.le (cutcont.continuousOn.mul fcont)
  rw [← center value slope,← intervalIntegral.integral_sub hf hg]
  refine intervalIntegral.integral_mono_on h0.le ?_ (hf.sub hg) (fun _ ht => weighted ht)
  apply Continuous.intervalIntegrable
  unfold cubic
  fun_prop

theorem tail_discounts {L : ℝ} (hl : h ≤ L) :
    (∫ t in (0:ℝ)..L, discounted t) + h/2*value ≤ (∫ t in (0:ℝ)..L, factor t) := by
  have hf : IntervalIntegrable factor volume 0 h :=
    ContinuousOn.intervalIntegrable_of_Icc h0.le fcont
  have hg : IntervalIntegrable discounted volume 0 h :=
    ContinuousOn.intervalIntegrable_of_Icc h0.le (cutcont.continuousOn.mul fcont)
  have c : ContinuousOn factor (Icc h L) :=
    fcont.mono (Icc_subset_Icc h0.le le_rfl)
  have i : IntervalIntegrable factor volume h L :=
    c.intervalIntegrable_of_Icc hl
  have j : IntervalIntegrable discounted volume h L :=
    ContinuousOn.intervalIntegrable_of_Icc hl (cutcont.continuousOn.mul c)
  have k : (∫ t in h..L, discounted t) = ∫ t in h..L, factor t := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hl]
    exact fun _ ht => after ht.1
  rw [← intervalIntegral.integral_add_adjacent_intervals hf i,
    ← intervalIntegral.integral_add_adjacent_intervals hg j,k]
  linarith only [credit]

theorem pole_bound {L : ℝ} (hl : h ≤ L) :
    8*C*(∫ t in (0:ℝ)..L, discounted t) < 0.2294533693877 := by
  have hc : 0 < 8*C := by norm_num [C]
  have hi := mul_le_mul_of_nonneg_left ((tail_discounts hl).trans (uncut (h0.le.trans hl))) hc.le
  have hz : 0.0008763402053975 < 8*C*(h/2*value) := by norm_num [C,h,value]
  linarith only [hi,hz,before_ramp]

#print axioms center
#print axioms pole_bound

end
end PrimeWindows.Brun.Pole
