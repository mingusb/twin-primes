module
public import MassExact
public import FanGain
public import UnionGain
public import AutoBounds

@[expose] public section


/-! Change the prices of three disjoint debits in the Chen inequality.
The estimate of the individual prime marks no longer uses a higher
distribution level. All remaining estimates of prime sums are explicit. -/
namespace Calculator.SharpRows
open Real Filter PrimeWindows PrimeWindows.Regions PrimeWindows.Triple
open PrimeWindows.Benchmark PrimeWindows.Benchmark.Overlap SieveDigits
noncomputable section
set_option maxRecDepth 12000
set_option maxHeartbeats 2500000

def onePrice : ℝ := 0.111039 + 1.169696 - SieveWindow.saving10

theorem head : onePrice < 1.2767665074 := by
  unfold onePrice
  linarith only [SieveWindow.gain]


def Ordinary : Prop := ∀ η : ℝ, 0 < η → ∀ᶠ x : ℕ in atTop,
    Marked.singles x ≤ (onePrice+η)*forecast x


theorem retained (l : LargePool 1.288268806639959) (fee : StripPrice 3 4 K) :
    SmallPool 0.35310448789840 := by
  apply certified_floor l fee
  norm_num [debitHi]

theorem strip_room : (0.00771966485563:ℝ) <
    1.288268806639959-K*log (5000/3372) := by
  have q := (PatternMass.ledger 15 (x:=5000/3372) (by decide +kernel)).2.2
  have d : PatternMass.hi 15 (5000/3372) ≤ 393931872294492/10^15 := by decide +kernel
  have u := q.trans ((Rat.cast_le (K:=ℝ)).mpr d)
  push_cast at u
  unfold K
  linarith only [u]

theorem tight (l : LargePool 1.288268806639959) (fee : StripPrice 3372 5000 K) :
    Supply 3372 5000 0.00771966485563 := by
  apply excluded_transfer l fee
  simpa only [Nat.cast_ofNat] using strip_room

#print axioms retained
#print axioms tight
