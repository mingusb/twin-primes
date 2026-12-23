import LiveCap
import Reprice

namespace Calculator.LiveValues
open Real Filter PrimeWindows PrimeWindows.Benchmark SieveDigits TwinCharge
open PrimeWindows.TwinBins
noncomputable section
set_option maxHeartbeats 800000
set_option maxRecDepth 3800
attribute [local irreducible] trial

def liveCorrection : ℝ := 0.00147003
def liveSwitch : ℝ := 3.26566

theorem correction : liveCorrection < DoubleSieve.credit := DoubleSieve.profit

theorem upper_alt : Alternative.limit ≤ Calculator.upper liveSwitch (livePair+liveCorrection) ∧
    Calculator.upper liveSwitch (livePair+liveCorrection) < 3.185798792 := by
  have l : exp (-eulerMascheroniConstant) ≤ 1/1.781072415 := by
    rw [exp_neg,one_div]
    simpa only [one_div] using (one_div_lt_one_div_of_lt (by norm_num) exp_floor).le
  constructor
  · unfold Alternative.limit Overlap.cap Calculator.upper liveSwitch livePair
    linarith only [l,area_floor,PairPrice.integral,correction]
  · norm_num [Calculator.upper,liveSwitch,livePair,liveCorrection]

def originalSwitch := switchedPrice (5.81637*exp (-eulerMascheroniConstant))

theorem priceFromOriginal (h : originalSwitch) : switchedPrice liveSwitch := by
  have l : exp (-eulerMascheroniConstant) ≤ 1/1.781072415 := by
    rw [exp_neg,one_div]
    simpa only [one_div] using (one_div_lt_one_div_of_lt (by norm_num) exp_floor).le
  intro ε ep
  filter_upwards [h ε ep] with x b
  refine b.trans (mul_le_mul_of_nonneg_right (add_le_add_left ?_ _) (forecast_ge _))
  unfold liveSwitch TwinCharge.mass
  linarith only [l]

theorem originalPriceLimit (b : Alternative.first) (s : Alternative.extra)
    (r : restored PairBand.saving) (h : originalSwitch) : CountLimit 3.185798792 :=
  Alternative.new_cap b s r (priceFromOriginal h)
#print axioms upper_alt
#print axioms originalPriceLimit
end
end Calculator.LiveValues
