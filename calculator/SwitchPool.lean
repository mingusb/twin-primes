import SwitchWitnesses

namespace Calculator.Switching
open PrimeWindows PrimeWindows.Benchmark PrimeWindows.Triple PrimeWindows.TwinBins
open Finset Classical Real Filter
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 5000

variable {x n r s q : ℕ} {L : List ℝ} {z u v : ℝ}

open TwinCharge ChenCharge SharpRows SieveDigits Overlap LiveValues PrimeWindows.Regions
attribute [local irreducible] trial area TwinCharge.normal PairBand.saving DoubleSieve.credit

/-- Keep the three millionths left unused by the rounded signed subtotal. -/
theorem exact_signed (h : ChenCharge.Rows) : ChenCharge.low marked 10.59552783 := by
  intro e he
  have p : 0 < e/9 := by positivity
  filter_upwards [h.first _ p,h.second _ p,h.third _ p,h.pair _ p,h.mark _ p,h.fourth _ p]
    with x a b c d f g
  rw [ChenCharge.decompose]
  linarith only [a,b,c,d,f,g,forecast_ge x]

def bill21 := onePrice + 0.245969 - scaled li + K*total - denseJ

theorem fee_bound (h : Ordinary) (r : After ChenCharge.extra (scaled li))
    (q : Cost K denseJ) : TwinCharge.up new21 bill21 := by
  intro e he
  have p : 0 < e/3 := by positivity
  filter_upwards [h _ p, r _ p, q _ p] with x a b c
  apply (comparison x).2.trans
  unfold bill21
  linarith only [a,b,c]

theorem price21_cut : bill21 < 5.441919321942984 := by
  have a := mul_le_mul_of_nonneg_left PatternMass.exact_total.le (show 0≤K by norm_num [K])
  have t := li_score
  unfold livePool at t
  unfold bill21
  linarith only [t,a,SharpRows.head]

theorem pool_from_two {s b m : ℝ} (h : ChenCharge.low marked s)
    (c : TwinCharge.up new21 b) (gap : 4*m < s-b) : LargePool m := by
  let e := (s-b-4*m)/2
  have ep : 0 < e := by unfold e; linarith only [gap]
  filter_upwards [h _ ep,c _ ep] with x a d
  unfold e at a d
  linarith only [a,d,(comparison x).1]

theorem live_pool (s : ChenCharge.Rows) (h : Ordinary) (r : After ChenCharge.extra (scaled li))
    (q : Cost K denseJ) : LargePool 1.288402127014254 :=
  pool_from_two (exact_signed s) (fee_bound h r q) (by linarith only [price21_cut])

theorem stronger_strips (s : LargePool 1.288402127014254)
    (a : StripPrice 3 4 K) (b : StripPrice 3372 5000 K) :
    SmallPool 0.353237808272697 ∧ Supply 3372 5000 0.00785298522992 := by
  constructor
  · exact certified_floor s a (by norm_num [debitHi])
  · apply excluded_transfer s b
    push_cast
    have q := (PatternMass.ledger 15 (x:=5000/3372) (by decide +kernel)).2.2
    have d : PatternMass.hi 15 (5000/3372) ≤ 393931872294492/10^15 := by decide +kernel
    have u := q.trans ((Rat.cast_le (K:=ℝ)).mpr d)
    push_cast at u
    unfold K
    linarith only [u]

#print axioms exact_signed
#print axioms fee_bound
#print axioms live_pool
#print axioms stronger_strips

end
end Calculator.Switching
