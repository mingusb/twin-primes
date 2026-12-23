module
public import MeasuredDefs

@[expose] public section


namespace Calculator.BenchSignals
noncomputable section

/-- Direct-only price on the ordered triple grid. -/
def directTripleCredit : ℝ := 0.0085137282476
/-- Lower bound for the sum of the two six-factor deductions at Li's price. -/
def bothSixCredits : ℝ := 0.01782993646422
/-- The late-window deficit is reduced by nine times the E22 increase. -/
def missingAtNine (a c : ℝ) := a - 9*c

end
end Calculator.BenchSignals
