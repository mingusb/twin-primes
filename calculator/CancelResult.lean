import CancelPrice

namespace Calculator.Switching.More
open PrimeWindows PrimeWindows.Triple PrimeWindows.Benchmark Finset Real Filter Classical
open TwinCharge ChenCharge SharpRows SieveDigits Overlap LiveValues PrimeWindows.Regions
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 5000

theorem two_strips {l a b : ℝ} (s : LargePool l)
    (p : StripPrice 3 4 K) (q : StripPrice 3372 5000 K)
    (sa : a ≤ l-debitHi) (sb : b < l-K*(393931872294492/10^15)) :
    SmallPool a ∧ Supply 3372 5000 b := by
  refine ⟨certified_floor s p sa,?_⟩
  apply excluded_transfer s q
  push_cast
  have r := (PatternMass.ledger 15 (x:=5000/3372) (by decide +kernel)).2.2
  have d : PatternMass.hi 15 (5000/3372) ≤ 393931872294492/10^15 := by decide +kernel
  have u := r.trans ((Rat.cast_le (K:=ℝ)).mpr d)
  push_cast at u
  unfold K at *
  linarith only [u,sb]

theorem joint (s : ChenCharge.Rows) (h : Ordinary) (r : After ChenCharge.extra credit)
    (q : Cost K denseJ) : LargePool 1.288597718360015 :=
  enough s h r q (by norm_num [K,denseJ])

theorem with_strips (s : LargePool 1.288597718360015)
    (p : StripPrice 3 4 K) (q : StripPrice 3372 5000 K) :
    SmallPool 0.353433399618458 ∧ Supply 3372 5000 0.008048576575688 :=
  two_strips s p q (by norm_num [debitHi]) (by norm_num [K])

#print axioms joint
#print axioms with_strips
