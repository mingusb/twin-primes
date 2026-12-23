module
public import QuadMass

@[expose] public section


/-! Positive signed score on starts with at most three prime factors.
The left filter is essential. No primality requirement on the start is
silently imposed or discarded. -/
namespace GapTwo.Quad
open Strip GapTwo.Left GapTwo.Shared
open Real Finset Filter Classical
open ArithmeticFunction hiding log
noncomputable section






end
end GapTwo.Quad
