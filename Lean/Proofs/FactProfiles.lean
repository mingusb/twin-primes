module
public import FactExact

@[expose] public section


/-! The three codes agree with the rule table. 0 = abstain, 1 = yes,
2 = no. The decoder gets only the observed codes. -/
namespace ShiftTest.Facts
open Classical Finset
noncomputable section





def truePairs (X : ℕ) := (band X).filter Twins





end
end ShiftTest.Facts
