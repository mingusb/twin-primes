module
public import Submission.BombieriVinogradov.Helpers.ComplexAnalysis.DivisorIndexTransport
public import Submission.BombieriVinogradov.Proof.SiegelWalfisz.ExplicitFormula.Definitions
public import Submission.BombieriVinogradov.Proof.SiegelWalfisz.ExplicitFormula.RetainedZeroValues
public import Submission.BombieriVinogradov.Proof.SiegelWalfisz.ZeroFree.CompletedNormalization
public import Submission.BombieriVinogradov.Proof.SiegelWalfisz.ZeroFree.CompletedZeroIndex
public import Submission.BombieriVinogradov.Proof.SiegelWalfisz.ZeroFree.CompletedZeroValue
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Analysis.Meromorphic.Divisor
public import Mathlib.Data.Complex.Basic
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Set.Defs
public import Mathlib.NumberTheory.DirichletCharacter.Basic

@[expose] public section


/-!
# Transporting retained zero values at equal positive-half-plane multiplicity

The value, strict strip, ordinate cutoff and optional exclusions are kept
unchanged. Only the finite divisor-index label is transported.
-/
set_option autoImplicit false

namespace BombieriVinogradov.SiegelWalfisz

theorem mem_retainedCriticalZeroValues_of_completedMultiplicity_eq
    {N M : Nat} [NeZero N] [NeZero M]
    (chi : DirichletCharacter Complex N) (psi : DirichletCharacter Complex M)
    (hCount : forall s : Complex, 0 < s.re ->
      Int.toNat (MeromorphicOn.divisor (symmetricCompletedLFunction chi)
        (Set.univ : Set Complex) s) =
      Int.toNat (MeromorphicOn.divisor (symmetricCompletedLFunction psi)
        (Set.univ : Set Complex) s))
    (T : Real) (exceptional : Option Complex) {rho : Complex}
    (hrho : rho ∈ (retainedCriticalZeroValues chi T exceptional : Set Complex)) :
    rho ∈ (retainedCriticalZeroValues psi T exceptional : Set Complex) := by
  classical
  have hWitness := Finset.mem_image.mp hrho
  let p : SymmetricCompletedZeroIndex chi := hWitness.choose
  have hp : p ∈ (retainedCriticalZeroIndices chi T exceptional :
      Set (SymmetricCompletedZeroIndex chi)) := hWitness.choose_spec.1
  have hpValue : symmetricCompletedZeroValue p = rho := hWitness.choose_spec.2
  have hParts := mem_retainedCriticalZeroIndices_iff.mp hp
  have hStrip := mem_criticalStripZeroTruncation_iff.mp hParts.1
  have hRe : 0 < (symmetricCompletedZeroValue p).re := hStrip.1
  have hMove :=
    BombieriVinogradov.ComplexAnalysis.exists_nonzeroDivisorIndex_of_multiplicity_eq
      (g := symmetricCompletedLFunction psi) p
      (hCount (symmetricCompletedZeroValue p) hRe)
  let q : SymmetricCompletedZeroIndex psi := hMove.choose
  have hqValue : symmetricCompletedZeroValue q = symmetricCompletedZeroValue p :=
    hMove.choose_spec
  have hqTruncated : q ∈ (criticalStripZeroTruncation psi T :
      Set (SymmetricCompletedZeroIndex psi)) := by
    apply mem_criticalStripZeroTruncation_iff.mpr
    change And (0 < (symmetricCompletedZeroValue q).re)
      (And ((symmetricCompletedZeroValue q).re < 1)
        (abs (symmetricCompletedZeroValue q).im < T))
    rw [hqValue]
    exact hStrip
  have hqKept : IsRetainedZero exceptional (symmetricCompletedZeroValue q) := by
    rw [hqValue]
    exact hParts.2
  have hqRetained : q ∈ (retainedCriticalZeroIndices psi T exceptional :
      Set (SymmetricCompletedZeroIndex psi)) :=
    mem_retainedCriticalZeroIndices_iff.mpr (And.intro hqTruncated hqKept)
  exact Finset.mem_image.mpr
    (Exists.intro q (And.intro hqRetained (hqValue.trans hpValue)))

theorem retainedCriticalZeroValues_eq_of_completedMultiplicity_eq
    {N M : Nat} [NeZero N] [NeZero M]
    (chi : DirichletCharacter Complex N) (psi : DirichletCharacter Complex M)
    (hCount : forall s : Complex, 0 < s.re ->
      Int.toNat (MeromorphicOn.divisor (symmetricCompletedLFunction chi)
        (Set.univ : Set Complex) s) =
      Int.toNat (MeromorphicOn.divisor (symmetricCompletedLFunction psi)
        (Set.univ : Set Complex) s))
    (T : Real) (exceptional : Option Complex) :
    retainedCriticalZeroValues chi T exceptional =
      retainedCriticalZeroValues psi T exceptional := by
  classical
  apply Finset.ext
  intro rho
  exact Iff.intro
    (fun h => mem_retainedCriticalZeroValues_of_completedMultiplicity_eq
      chi psi hCount T exceptional h)
    (fun h => mem_retainedCriticalZeroValues_of_completedMultiplicity_eq
      psi chi (fun s hs => (hCount s hs).symm) T exceptional h)

end BombieriVinogradov.SiegelWalfisz
