module
public import Strip.Spec

@[expose] public section


/-! The three-factor count. The cutoff uses 2X+2 even at the left
endpoint. Multiplicity is retained, including squares and cubes. -/
namespace Strip.Triple
open Finset ArithmeticFunction Filter Classical
noncomputable section

def target (X : ℕ) :=
  ((primes X).filter fun p => (2*X+2)^3 < (p+2).minFac^11).filter
    fun p => cardFactors (p+2) = 3

def Bound (c : ℝ) : Prop := ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in atTop,
    ((target X).card:ℝ) ≤ (c+ε)*forecast X

end
end Strip.Triple
