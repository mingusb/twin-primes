module
public import TailReward
public import Shared

@[expose] public section


/-! One score for every multiplicity.  Its unnormalized sum is a
comparison of two tilted moments, neither of which contains the
predicate "the neighbor is prime".  Factoring it still reveals that
predicate. -/
namespace GapTwo.Soft
open Strip Finset Filter
open ArithmeticFunction hiding log
noncomputable section

def mass (r : ℝ) (X : ℕ) := Tail.total (fun k => r^(k-1)) X
def twins (X : ℕ) := (primes X).filter fun p => Nat.Prime (p+2)





end
end GapTwo.Soft
