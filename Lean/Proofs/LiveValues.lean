module
public import LateThreshold
public import ScoreProof
public import ShiftTransferRows

@[expose] public section


/-! Formulas shared by the calculator and the late-window comparison.
The two denominator bounds and the numerator bound include the tolerance. -/
namespace Calculator.LiveValues
open PrimeWindows PrimeWindows.Benchmark PrimeWindows.Gap PrimeWindows.Triple
open SieveDigits Recompute
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

def liveP : ℝ := 0.95537383807583
def liveNew : ℝ := 0.95534895006331
def liveC : ℝ := 0.01670483142510
def liveJ : ℝ := 0.0099051411393
def livePool (k six layer : ℝ) := (9.0727893226+six-k*1.213997009798503+layer)/4
def liveStrip : ℝ := 0.393931872294492
def livePair : ℝ := 0.00159551748790439539514





theorem values :
    1.288268806639960 ≤ livePool K liveC liveJ ∧
    livePool K liveC liveJ < 1.288268806639961 ∧
    0.35310448789840 ≤ 1.288268806639960 - debitHi ∧
    1.288268806639960 - debitHi < 0.35310448789841 ∧
    0.00771966485563 ≤ keep 1.288268806639960 K liveStrip ∧
    keep 1.288268806639960 K liveStrip < 0.00771966485564 := by
  norm_num [K,livePool,liveC,liveJ,debitHi,keep,liveStrip]




#print axioms values
end
end Calculator.LiveValues
