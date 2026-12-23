module
public import ThinUniform

@[expose] public section


/-! The same A works for every k, including k chosen after X. -/
namespace GapTwo.Thin
open Strip Filter Finset Real Classical
open ArithmeticFunction hiding log
noncomputable section



def exactCount (X k : ℕ) :=
  (primes X).filter fun p => cardFactors (p+2) = k


end
end GapTwo.Thin
