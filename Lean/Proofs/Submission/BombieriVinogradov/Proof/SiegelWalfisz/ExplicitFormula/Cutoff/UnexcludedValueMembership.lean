module
public import Submission.BombieriVinogradov.Proof.SiegelWalfisz.ExplicitFormula.CriticalStripZeroValues
public import Submission.BombieriVinogradov.Proof.SiegelWalfisz.ExplicitFormula.Definitions
public import Submission.BombieriVinogradov.Proof.SiegelWalfisz.ExplicitFormula.RetainedZeroValues
public import Submission.BombieriVinogradov.Proof.SiegelWalfisz.ZeroFree.CompletedZeroIndex
public import Submission.BombieriVinogradov.Proof.SiegelWalfisz.ZeroFree.CompletedZeroValue
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Data.Complex.Basic
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Set.Defs
public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.NumberTheory.LSeries.DirichletContinuation

@[expose] public section


/-!
# Ordinary zeros in the unexcluded finite value set

The primitive completed-index witness preserves the exact L-function zero
and its strict height cutoff.
-/
set_option autoImplicit false

namespace BombieriVinogradov.SiegelWalfisz

theorem mem_unexcludedCriticalZeroValues_of_LFunction_eq_zero
    {N : Nat} [NeZero N] {chi : DirichletCharacter Complex N}
    (hchi : Ne chi 1) (hPrimitive : DirichletCharacter.IsPrimitive chi)
    {rho : Complex} (hPos : 0 < rho.re) (hLt : rho.re < 1)
    {T : Real} (hHeight : abs rho.im < T) (hZero : chi.LFunction rho = 0) :
    rho ∈ (retainedCriticalZeroValues chi T none : Set Complex) := by
  classical
  have hWitness := exists_mem_criticalStripZeroTruncation_of_LFunction_eq_zero
    hchi hPrimitive hPos hLt hHeight hZero
  let p : SymmetricCompletedZeroIndex chi := hWitness.choose
  have hp : p ∈ (criticalStripZeroTruncation chi T :
      Set (SymmetricCompletedZeroIndex chi)) := hWitness.choose_spec.1
  have hValue : symmetricCompletedZeroValue p = rho := hWitness.choose_spec.2
  have hpNone : p ∈ (retainedCriticalZeroIndices chi T none :
      Set (SymmetricCompletedZeroIndex chi)) :=
    mem_retainedCriticalZeroIndices_iff.mpr (And.intro hp True.intro)
  exact Finset.mem_image.mpr (Exists.intro p (And.intro hpNone hValue))

end BombieriVinogradov.SiegelWalfisz
