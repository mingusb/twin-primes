module
public import FactProfiles

@[expose] public section


/-! Infer the number of prime factors with multiplicity by testing one
candidate and at most two residuals. Each residual obeys the same bound
as the original candidate. -/
namespace ShiftTest.Facts
open Finset Classical ArithmeticFunction
noncomputable section



/-- The numbers 0 through 4 mean prime, close pair, wide pair, triple
and quadruple. Factors are counted with repetitions. -/
def category (n k : ℕ) : ℕ :=
  if k = 1 then 0 else if k = 2 then if closeFactors n then 1 else 2 else k

def label (n : ℕ) := category n (cardFactors n)


def population (X i : ℕ) :=
  (looseRows X).filter fun p => label (p+2) = i


end
end ShiftTest.Facts
