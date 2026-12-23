module
public import Submission.BombieriVinogradov.Proof.SiegelWalfisz.ExplicitFormula.Contour.Definitions
public import Submission.BombieriVinogradov.Proof.SiegelWalfisz.ExplicitFormula.Residue.Origin.RegularizedDefinitions
public import Mathlib.Analysis.Meromorphic.Order
public import Mathlib.Data.Complex.Basic
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Set.Lattice
public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import PrimeNumberTheoremAnd.Rectangle
public import PrimeNumberTheoremAnd.ResidueCalcOnRectangles

@[expose] public section


/-!
# Centered regularized contour residue sum

This module centers the regularized contour residue sum at x equals one.
-/
set_option autoImplicit false

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz

/-- The centered contour residue sum is its x-value minus its value at one. -/
def centeredRegularizedContourResidueSum
    {N : Nat} [NeZero N] (chi : DirichletCharacter Complex N)
    (x : Nat) (U c T : Real) : Complex :=
  sumResiduesIn (regularizedExplicitFormulaIntegrand chi x)
      (Set.inter
        (Complex.Rectangle (explicitFormulaContourLowerLeft U T)
          (explicitFormulaContourUpperRight c T))
        {rho | meromorphicOrderAt
          (regularizedExplicitFormulaIntegrand chi x) rho < 0}) -
    sumResiduesIn (regularizedExplicitFormulaIntegrand chi 1)
      (Set.inter
        (Complex.Rectangle (explicitFormulaContourLowerLeft U T)
          (explicitFormulaContourUpperRight c T))
        {rho | meromorphicOrderAt
          (regularizedExplicitFormulaIntegrand chi 1) rho < 0})


end BombieriVinogradov.SiegelWalfisz
