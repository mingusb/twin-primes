module
public import Submission.BombieriVinogradov.Proof.SiegelWalfisz.ExplicitFormula.Integrand
public import Mathlib.Data.Complex.Basic
public import Mathlib.Data.Real.Basic
public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import PrimeNumberTheoremAnd.ResidueCalcOnRectangles

@[expose] public section


/-!
# Centered top contour integral

This module isolates the top horizontal segment of the centered contour.
-/
set_option autoImplicit false

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz

/-- Difference of the top horizontal integrals at x and at one. -/
def centeredExplicitFormulaTopBoundaryIntegral
    {N : Nat} [NeZero N] (chi : DirichletCharacter Complex N)
    (x : Nat) (U c T : Real) : Complex :=
  HIntegral' (explicitFormulaIntegrand chi x) (-U) c T -
    HIntegral' (explicitFormulaIntegrand chi 1) (-U) c T


end BombieriVinogradov.SiegelWalfisz
