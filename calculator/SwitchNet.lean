import SwitchPool

namespace Calculator.Switching
open PrimeWindows PrimeWindows.Benchmark PrimeWindows.Triple PrimeWindows.TwinBins
open Finset Classical Real Filter
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 5000

variable {x n r s q : ℕ} {L : List ℝ} {z u v : ℝ}

open TwinCharge ChenCharge SharpRows SieveDigits Overlap LiveValues PrimeWindows.Regions
attribute [local irreducible] trial area TwinCharge.normal PairBand.saving DoubleSieve.credit

def signed20 (x : ℕ) := signed (trial x).orig x - (trial x).singles x
def net20 := TwinCharge.base - 2*(TwinCharge.normal + DoubleSieve.credit)
theorem input20 (f : Alternative.first) (s : Alternative.extra) :
    TwinCharge.up signed20 net20 := by
  intro e h
  have p : 0 < e/2 := by positivity
  filter_upwards [f _ p,s _ p] with x a b
  unfold signed20 net20
  rw [← Alternative.split]
  linarith only [a,b]

theorem count_from_two {g : ℝ} (f : TwinCharge.up signed20 net20)
    (w : TwinCharge.up new20 (priceNew g)) :
    CountLimit (Overlap.cap g (PairBand.saving+DoubleSieve.credit)) := by
  intro ε h
  have a := initial_cost (d:=0.725) (show 0 < ε/3 by positivity) (by norm_num) (by norm_num)
  rw [show (1:ℝ)-0.725 = 0.275 by norm_num] at a
  filter_upwards [a,f _ h,w _ h,eventually_ge_atTop 1] with x m t j k
  have c := clean_cover (trial x) x
  rw [last x k] at c
  unfold priceNew new20 TwinCharge.mass at j
  unfold signed20 net20 TwinCharge.base at t
  unfold Overlap.cap
  linarith only [m,t,c,j,mul_nonneg h.le (forecast_ge x)]

#print axioms input20
#print axioms count_from_two

end
end Calculator.Switching
