module
public import BenchSignals

@[expose] public section


namespace Calculator.BenchSignals
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000

/-- Extra pairs are priced at a common endpoint if only the total is known.
The 20-row certificate has a slightly higher value. -/
def beyondBlock : ℝ := 8277929398455539665796/10^30
def pricePairs (pairs : ℝ) := 2*pairs/10000060000000000000
def reportedConstant (credit weight : ℝ) :=
  1.834700669441 + 0.007101023021782953990807654414 + credit - 2*weight/10^18
def priorTail : ℝ := 0.2344526767
def integralTail : ℝ := 0.23443714806741
def productTail : ℝ := 0.234437090640462104
def priceUpper (tail weight : ℝ) :=
  1.841558965528946209851500326200 + tail + 2*weight/999999999999999990
def fullLower (credit : ℝ) := 1.841801697048966723398140312167+credit
def fullUpper (tail : ℝ) := 1.841558960942748296898273594209+tail
def groupCredit (improvedSigned : ℝ) := 3.185724292952299-2*improvedSigned/5

end
end Calculator.BenchSignals
