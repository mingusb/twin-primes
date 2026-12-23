import GroupResult
import GroupPacking
import ConvolutionBound

namespace Calculator.GroupPrice
open Calculator.Cone MeasureTheory Set
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 4500

open PrimeWindows PrimeWindows.Benchmark PrimeWindows.TwinBins
open PrimeWindows.Benchmark.Overlap PrimeWindows.Benchmark.SieveDigits
open Calculator.TwinCharge Calculator.Switching Filter Real
attribute [local irreducible] trial SieveDigits.area TwinCharge.normal PairBand.saving DoubleSieve.credit total

def joined (x : ℕ) := signed20 x + new20 x
def basePrice := TwinCharge.base - 2*(SieveDigits.area+PairBand.saving)+li*TwinCharge.mass
def budgetAt (d : ℝ) := TwinCharge.up joined (basePrice - total - 2*d)

theorem combine {d f c : ℝ} (s : TwinCharge.up signed20 f) (w : TwinCharge.up new20 c)
    (v : f+c ≤ basePrice - total - 2*d) : budgetAt d := by
  intro ε h
  have p : 0 < ε/2 := by positivity
  filter_upwards [s _ p,w _ p] with x a b
  unfold joined
  linarith only [a,b,mul_le_mul_of_nonneg_right v (forecast_ge x)]

theorem only_initial (f : prior) (s : removed) (w : bill) : budgetAt 0 := by
  have p : TwinCharge.up signed20 (TwinCharge.base-2*TwinCharge.normal) := by
    intro ε h
    have e : 0 < ε/2 := by positivity
    filter_upwards [f _ e,s _ e] with x a b
    unfold signed20
    linarith only [a,b]
  apply combine p w
  unfold basePrice priceNew
  linarith

theorem enhanced (f : Alternative.first) (s : Alternative.extra) (w : bill) :
    budgetAt DoubleSieve.credit := by
  apply combine (input20 f s) w
  unfold basePrice priceNew net20
  linarith

theorem pool {d : ℝ} (w : budgetAt d) :
    CountLimit (Overlap.cap li (PairBand.saving+d)-total/5) := by
  intro ε h
  have a := initial_cost (d:=0.725) (show 0 < ε/2 by positivity) (by norm_num) (by norm_num)
  rw [show (1:ℝ)-0.725 = 0.275 by norm_num] at a
  filter_upwards [a,w _ h,eventually_ge_atTop 1] with x m j k
  have c := clean_cover (trial x) x
  rw [TwinCharge.last x k] at c
  unfold joined signed20 new20 basePrice TwinCharge.mass TwinCharge.base at j
  unfold Overlap.cap
  linarith only [m,c,j,mul_nonneg h.le (forecast_ge x)]

theorem limit {t d : ℝ} (w : budgetAt d)
    (h : 3.185724292952299-2*d/5 ≤ t) : CountLimit t := by
  intro ε p
  filter_upwards [pool w ε p] with x v
  apply v.trans
  apply mul_le_mul_of_nonneg_right _ (forecast_ge x)
  linarith only [price_line d,earned,h]

theorem simple (f : prior) (s : removed) (w : bill) :
    CountLimit 3.185724292952299 := limit (only_initial f s w) (by norm_num)

theorem undercount (w : budgetAt (-0.0003260986192525)) :
    CountLimit 3.1858547324 := limit w (by norm_num)

#print axioms simple
#print axioms undercount
end
end Calculator.GroupPrice
