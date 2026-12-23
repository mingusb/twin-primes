import BenchSignals
import BrunJoint
import DirectCredit

namespace Calculator.BenchSignals
open PrimeWindows PrimeWindows.checks PrimeWindows.Brun
open PrimeWindows.Brun.Repair PrimeWindows.Brun.Endpoint PrimeWindows.Brun.Running
open Table19
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000
attribute [local irreducible] partialSum common brun

theorem lower_display {s d e i j : ℝ}
    (p : upperMoments) (start : s ≤ partialSum (10^17))
    (x : Budget (10^17) dFull0 d i) (y : Budget (10^18) dFull1 e j) :
    lowerDrift s (chargeDrift (drift d e) (drift i j)) ≤ brun := by
  have a := Running.signed p x y
  change _ ≤ _ + chargeDrift (drift d e) (drift i j)/10^18 at a
  apply le_trans _ (includes (10^19))
  unfold lowerDrift
  generalize partialSum (10^17) = r at a start
  generalize partialSum (10^19) = h at a ⊢
  linarith only [a,start]

theorem upper_display {s t d e : ℝ} (start : partialSum (10^17) ≤ s)
    (tail : common ≤ t)
    (x : Under (10^17) dFull0 d) (y : Under (10^18) dFull1 e) :
    brun ≤ upperDrift s t d e := by
  apply le_trans (from_counts x y)
  unfold billHigh upperDrift
  generalize partialSum (10^17) = r at start ⊢
  linarith only [start,tail]

theorem exact_display (p : Prefix17) (m : Positions)
    (x : Census (expand dFull0)) (y : Census (expand dFull1)) {t : ℝ}
    (tail : common ≤ t) : brun ≤ Calculator.full right19 directDiscount t := by
  apply le_trans (tighter p m x y)
  unfold Calculator.full right19 directDiscount
  linarith only [tail]

#print axioms lower_display
#print axioms upper_display
#print axioms exact_display
end
end Calculator.BenchSignals
