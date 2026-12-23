module
public import TwoMoments

@[expose] public section


namespace GapTwo.Moments
open Strip Filter Real Finset Classical
open ArithmeticFunction hiding log
noncomputable section

def ratioRate (X : ℕ) := 1 / (2 * Drift.scale X)
def arbitrarily (P : ℕ → Prop) := ∀ N : ℕ, ∃ X ≥ N, P X






end
end GapTwo.Moments
