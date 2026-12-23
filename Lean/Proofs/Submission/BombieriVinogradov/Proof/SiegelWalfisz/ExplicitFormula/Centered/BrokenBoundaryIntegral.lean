module
public import Submission.BombieriVinogradov.Proof.SiegelWalfisz.ExplicitFormula.Contour.Definitions
public import Submission.BombieriVinogradov.Proof.SiegelWalfisz.ExplicitFormula.Integrand
public import Mathlib.Data.Complex.Basic
public import Mathlib.Data.Real.Basic
public import Mathlib.NumberTheory.DirichletCharacter.Basic

@[expose] public section


/-!
# Centered explicit-formula broken boundary

This module centers the finite broken-boundary integral at x equals one while
keeping the same rectangle.
-/
set_option autoImplicit false

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz

/-- The centered broken boundary is its x-value minus its value at one. -/
def centeredExplicitFormulaBrokenBoundaryIntegral
    {N : Nat} [NeZero N] (chi : DirichletCharacter Complex N)
    (x : Nat) (U c T : Real) : Complex :=
  explicitFormulaBrokenBoundaryIntegral (explicitFormulaIntegrand chi x) U c T -
    explicitFormulaBrokenBoundaryIntegral (explicitFormulaIntegrand chi 1) U c T


end BombieriVinogradov.SiegelWalfisz
