module
public import ShiftedIntake
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius

@[expose] public section


/-! Use the negative Möbius class in Hughes, arXiv:2612.15815,
Corollary 10. The roughness cutoff is an input. The stated size of the
population in the preprint is never assumed for a larger cutoff.
Compare the case split in Ebadi, arXiv:2612.25640, Lemma 2.2. -/
namespace SingleBase.OddPopulation
open Finset ArithmeticFunction SieveFusion FactorRange
noncomputable section







end
end SingleBase.OddPopulation
