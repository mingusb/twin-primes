module
public import Submission.BombieriVinogradov.Proof.SiegelWalfisz.ExplicitFormula.Definitions
public import Submission.BombieriVinogradov.Proof.SiegelWalfisz.ExplicitFormula.RetainedZeroValues
public import Submission.BombieriVinogradov.Proof.SiegelWalfisz.ZeroFree.CompletedZeroIndex
public import Submission.BombieriVinogradov.Proof.SiegelWalfisz.ZeroFree.CompletedZeroValue
public import Mathlib.Data.Complex.Basic
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Set.Defs
public import Mathlib.NumberTheory.DirichletCharacter.Basic

@[expose] public section


/-!
# Retained values as a restriction of the unexcluded truncation

An excluded pair removes complex values without changing the index or
multiplicity of any remaining zero.
-/
set_option autoImplicit false

namespace BombieriVinogradov.SiegelWalfisz

theorem mem_retainedCriticalZeroValues_iff_unexcluded_and_retained
    {N : Nat} [NeZero N] (chi : DirichletCharacter Complex N)
    (T : Real) (e : Option Complex) (rho : Complex) :
    rho ∈ (retainedCriticalZeroValues chi T e : Set Complex) <->
      And (rho ∈ (retainedCriticalZeroValues chi T none : Set Complex))
        (IsRetainedZero e rho) := by
  classical
  have hForward : rho ∈ (retainedCriticalZeroValues chi T e : Set Complex) ->
      And (rho ∈ (retainedCriticalZeroValues chi T none : Set Complex))
        (IsRetainedZero e rho) := by
    intro h
    have hWitness := Finset.mem_image.mp h
    let p : SymmetricCompletedZeroIndex chi := hWitness.choose
    have hp : p ∈ (retainedCriticalZeroIndices chi T e :
        Set (SymmetricCompletedZeroIndex chi)) := hWitness.choose_spec.1
    have hValue : symmetricCompletedZeroValue p = rho := hWitness.choose_spec.2
    have hParts := mem_retainedCriticalZeroIndices_iff.mp hp
    have hpNone : p ∈ (retainedCriticalZeroIndices chi T none :
        Set (SymmetricCompletedZeroIndex chi)) :=
      mem_retainedCriticalZeroIndices_iff.mpr (And.intro hParts.1 True.intro)
    have hNone : rho ∈ (retainedCriticalZeroValues chi T none : Set Complex) :=
      Finset.mem_image.mpr (Exists.intro p (And.intro hpNone hValue))
    have hKept : IsRetainedZero e rho := by
      rw [<- hValue]
      exact hParts.2
    exact And.intro hNone hKept
  have hBackward : And (rho ∈ (retainedCriticalZeroValues chi T none : Set Complex))
      (IsRetainedZero e rho) -> rho ∈ (retainedCriticalZeroValues chi T e : Set Complex) := by
    intro h
    have hWitness := Finset.mem_image.mp h.1
    let p : SymmetricCompletedZeroIndex chi := hWitness.choose
    have hp : p ∈ (retainedCriticalZeroIndices chi T none :
        Set (SymmetricCompletedZeroIndex chi)) := hWitness.choose_spec.1
    have hValue : symmetricCompletedZeroValue p = rho := hWitness.choose_spec.2
    have hParts := mem_retainedCriticalZeroIndices_iff.mp hp
    have hKept : IsRetainedZero e (symmetricCompletedZeroValue p) := by
      rw [hValue]
      exact h.2
    have hpKept : p ∈ (retainedCriticalZeroIndices chi T e :
        Set (SymmetricCompletedZeroIndex chi)) :=
      mem_retainedCriticalZeroIndices_iff.mpr (And.intro hParts.1 hKept)
    exact Finset.mem_image.mpr (Exists.intro p (And.intro hpKept hValue))
  exact Iff.intro hForward hBackward

end BombieriVinogradov.SiegelWalfisz
