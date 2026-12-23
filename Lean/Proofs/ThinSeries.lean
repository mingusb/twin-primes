module
public import ThinAll

@[expose] public section


/-! Add every multiplicity. The bound is uniform over discounts
r = r(X) with 0 ≤ r log log X ≤ 1/8. -/
namespace GapTwo.Thin
open Strip Finset Filter Real Classical
open ArithmeticFunction hiding log
noncomputable section

def stop (X : ℕ) := (∑ p ∈ primes X, cardFactors (p+2))+1





end
end GapTwo.Thin
