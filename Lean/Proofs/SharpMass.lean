module
public import SharpLocal

@[expose] public section


/-! An explicit leading constant. The unknown sieve cutoff Z will
only affect how far out the inequality applies. -/
namespace GapTwo.Sharp
open Strip Strip.Survivor Strip.Survivor.Ordinary Filter Real Finset Classical
noncomputable section

def size (X : ℕ) : ℝ := X / (log X)^2



end
end GapTwo.Sharp
