module
public import GroupTotal
public import PairGamma
public import SwitchJoint

@[expose] public section


namespace Calculator.GroupPrice
open Calculator.Cone MeasureTheory Set
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 4500

open PrimeWindows PrimeWindows.Benchmark PrimeWindows.TwinBins
open PrimeWindows.Benchmark.Overlap PrimeWindows.Benchmark.SieveDigits
open Calculator.TwinCharge Calculator.Switching Filter Real
attribute [local irreducible] trial SieveDigits.area TwinCharge.normal PairBand.saving DoubleSieve.credit total

def newRate : ℝ := 3.185136280952299
def bill := TwinCharge.up new20 (priceNew li-total)
def repairBill := TwinCharge.up (fun x => payment (trial x).next x) (li*TwinCharge.mass-total)

theorem items (p : PairBand.PairSieve) (r : repairBill) : bill := by
  intro e h
  have v : 0 < e/2 := by positivity
  filter_upwards [pair_iff.mpr p _ v,r _ v] with x a b
  apply (original_majorant x).trans
  unfold priceNew
  linarith only [a,b]

theorem group_discount : li*TwinCharge.mass-total < K*TwinCharge.mass-0.00038 := by
  have p := Ceiling.price.2
  unfold TwinCharge.mass K
  linarith only [p,earned]

theorem rebate_line :
    Overlap.cap li (PairBand.saving+DoubleSieve.credit)-total/5 < newRate := by
  unfold newRate
  linarith only [price_line DoubleSieve.credit,DoubleSieve.profit,earned]

theorem upper (f : Alternative.first) (s : Alternative.extra) (w : bill) :
    CountLimit newRate := by
  intro ε h
  have a := initial_cost (d:=0.725) (show 0 < ε/3 by positivity) (by norm_num) (by norm_num)
  rw [show (1:ℝ)-0.725 = 0.275 by norm_num] at a
  filter_upwards [a,f _ h,s _ h,w _ h,eventually_ge_atTop 1] with x m t u j k
  have c := clean_cover (trial x) x
  rw [TwinCharge.last x k] at c
  refine le_trans (b:=(Overlap.cap li (PairBand.saving+DoubleSieve.credit)-total/5+ε)*forecast x)
    ?_ (mul_le_mul_of_nonneg_right (add_le_add rebate_line.le le_rfl) (forecast_ge x))
  unfold priceNew new20 TwinCharge.mass at j
  rw [← Alternative.split]
  unfold Overlap.cap
  unfold TwinCharge.base at t
  linarith only [m,t,u,c,j,mul_nonneg h.le (forecast_ge x)]


#print axioms rebate_line
end
end Calculator.GroupPrice
