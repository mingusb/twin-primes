module
public import ChenShared

@[expose] public section

/-! One set of signed mass and error hypotheses for both ends of a
window. Changing either side produces a new exact break-even inequality. -/
namespace Calculator.SharedWindow
open PrimeWindows PrimeWindows.Benchmark PrimeWindows.TwinBins
open PrimeWindows.Triple Calculator.SharpRows Calculator.LiveValues
open Calculator.ChenCharge Calculator.TwinCharge SieveDigits Overlap
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
def upperRate : ℝ := 3.185798639492895
def keptRate : ℝ := 0.353237058272697

structure WindowInputs : Prop where
  original : Alternative.first
  moved : Alternative.extra
  pairs : PairBand.PairSieve
  pay : switchedPrice li
  rows : Rows
  ordinary : Ordinary
  products : After ChenCharge.extra (scaled li)
  triples : Cost K denseJ
  strip : StripPrice 3 4 K







end
end Calculator.SharedWindow
