module
public import Submission.BombieriVinogradov.Proof.SiegelWalfisz.ExplicitFormula.Integrand
public import Mathlib.Data.Complex.Basic
public import Mathlib.Data.Real.Basic
public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import PrimeNumberTheoremAnd.ResidueCalcOnRectangles

@[expose] public section


/-!
# Centered left contour integral

This module isolates the left vertical segment of the centered contour.
-/
set_option autoImplicit false

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz

/-- Difference of the left vertical integrals at x and at one. -/
def centeredExplicitFormulaLeftBoundaryIntegral
    {N : Nat} [NeZero N] (chi : DirichletCharacter Complex N)
    (x : Nat) (U T : Real) : Complex :=
  VIntegral' (explicitFormulaIntegrand chi x) (-U) (-T) T -
    VIntegral' (explicitFormulaIntegrand chi 1) (-U) (-T) T


end BombieriVinogradov.SiegelWalfisz
