module
public import SharpMass

@[expose] public section


/-! Remove Z from the leading constant. If X^(1/(k+8)) < Z then
log X < (k+8) log Z. Once log log X ≥ log Z and k ≥ 2, even the
trivial upper bound by the number of prime starts suffices. -/
namespace GapTwo.Sharp
open Strip Strip.Survivor.Ordinary Filter Finset Real Classical
open ArithmeticFunction hiding log
noncomputable section


end
end GapTwo.Sharp
