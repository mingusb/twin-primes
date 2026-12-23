module
public import LiveCap
public import Reprice

@[expose] public section


namespace Calculator.LiveValues
open Real Filter PrimeWindows PrimeWindows.Benchmark SieveDigits TwinCharge
open PrimeWindows.TwinBins
noncomputable section
set_option maxHeartbeats 800000
set_option maxRecDepth 3800
attribute [local irreducible] trial

def liveCorrection : ℝ := 0.00147003





end
end Calculator.LiveValues
