module
public import ShiftTransferRows
public import FrontBound

@[expose] public section


/-! An alternative to using a new product-distribution constant for E20.
Separate the old G2--G4 correction, the new G4 occurrence and the new G6
occurrence. Both prices for G4 refer to the same discrete single count,
split into the original range and its extension. -/
namespace Calculator.TwinCharge.Alternative
open Real Filter PrimeWindows PrimeWindows.Benchmark PrimeWindows.TwinBins
open PrimeWindows.Benchmark.SieveDigits PrimeWindows.Benchmark.Overlap
open DoubleSieve
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 6000
attribute [local irreducible] trial pre post bill DoubleSieve.prior initial

def opening := pre*(bill-DoubleSieve.prior)
def extension := post*bill + initial
theorem split : opening + extension = DoubleSieve.credit := by
  unfold opening extension DoubleSieve.credit
  ring

def first := up (fun x => signed (trial x).orig x) (base-2*opening)
def extra := down (fun x => (trial x).singles x) (2*(normal+extension))

theorem combine (b : first) (s : extra) (r : restored PairBand.saving) :
    up (fun x => signed (trial x).next x) (base-2*(area+PairBand.saving+DoubleSieve.credit)) := by
  intro ε ep
  have p : 0 < ε/3 := by positivity
  filter_upwards [b _ p,s _ p,r _ p] with x u v f
  rw [Change.separate,← split]
  linarith only [u,v,f]

def limit := Overlap.cap 3.26566 (PairBand.saving+DoubleSieve.credit)

theorem better : limit < 3.185798792 := by
  have l : exp (-eulerMascheroniConstant) ≤ 1/1.781072415 := by
    rw [exp_neg,one_div]
    simpa only [one_div] using (one_div_lt_one_div_of_lt (by norm_num) exp_floor).le
  unfold limit Overlap.cap
  linarith only [l,area_floor,PairPrice.integral,profit]

theorem new_cap (b : first) (s : extra) (r : restored PairBand.saving)
    (w : switchedPrice 3.26566) : CountLimit 3.185798792 := by
  intro ε h
  have a := initial_cost (d:=0.725) (show 0 < ε/2 by positivity) (by norm_num) (by norm_num)
  rw [show (1:ℝ)-0.725 = 0.275 by norm_num] at a
  filter_upwards [a,combine b s r ε h,w ε h,eventually_ge_atTop 1] with x m t v u
  have c := cover (trial x).next x
  rw [last x u] at c
  refine le_trans (b:=(limit+ε)*forecast x) ?_ (mul_le_mul_of_nonneg_right
    (add_le_add better.le le_rfl) (forecast_ge x))
  unfold limit Overlap.cap
  unfold base at t
  unfold mass at v
  linarith only [m,t,v,c,mul_nonneg h.le (forecast_ge x)]

#print axioms better
#print axioms new_cap
end
end Calculator.TwinCharge.Alternative
