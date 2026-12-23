module
public import Submission.BombieriVinogradov.Helpers.ComplexAnalysis.CpowDecayBound
public import Submission.BombieriVinogradov.Proof.SiegelWalfisz.CharacterEstimate.RetainedCutoffGap
public import Submission.BombieriVinogradov.Proof.SiegelWalfisz.ExplicitFormula.Cutoff.ASCIIExpansion
public import Submission.BombieriVinogradov.Proof.SiegelWalfisz.ExplicitFormula.Definitions
public import Submission.BombieriVinogradov.Proof.SiegelWalfisz.ExplicitFormula.Exceptional.ZeroFreeData
public import Submission.BombieriVinogradov.Proof.SiegelWalfisz.ExplicitFormula.RetainedZeroValues
public import Submission.BombieriVinogradov.Proof.SiegelWalfisz.ZeroFree.CompletedZeroIndex
public import Submission.BombieriVinogradov.Proof.SiegelWalfisz.ZeroFree.CompletedZeroValue
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Data.Complex.Basic
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Nat.Cast.Basic
public import Mathlib.Data.Nat.Cast.Order.Basic
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Set.Defs
public import Mathlib.NumberTheory.DirichletCharacter.Basic

@[expose] public section


/-!
# Exponential decay of the retained zero sum

The common zero-free gap supplies a decay factor in every summand.
The finite sum retains the original zero indices and their multiplicities.
-/
set_option autoImplicit false

namespace BombieriVinogradov.SiegelWalfisz

theorem norm_truncatedCriticalZeroSum_le_exp_gap_mul_reciprocal_sum
    {c : Real} (hc : 0 < c) {N x : Nat} [NeZero N]
    {chi : DirichletCharacter Complex N} (hN : 3 <= N) (hchi : Ne chi 1)
    (hPrimitive : DirichletCharacter.IsPrimitive chi)
    (hData : ExplicitFormulaZeroFreeData c chi)
    (e : Option Complex) (hChoice : IsExceptionalZeroChoice c chi e)
    (hx : 1 <= x) (T : Real) :
    norm (truncatedCriticalZeroSum chi x T e) <=
      ((x : Real) * Real.exp (-(c / (Real.log N + Real.log (T + 2))) * Real.log x)) *
        Finset.sum (retainedCriticalZeroIndices chi T e)
          (fun p => norm ((1 : Complex) / symmetricCompletedZeroValue p)) := by
  have hxReal : (1 : Real) <= (x : Real) := by
    have hRaw : ((1 : Nat) : Real) <= (x : Real) := Nat.cast_le.mpr hx
    simpa only [Nat.cast_one] using hRaw
  have hTerm (p : SymmetricCompletedZeroIndex chi)
      (hp : p ∈ (retainedCriticalZeroIndices chi T e :
        Set (SymmetricCompletedZeroIndex chi))) :
      norm ((x : Complex) ^ symmetricCompletedZeroValue p /
        symmetricCompletedZeroValue p) <=
      ((x : Real) * Real.exp (-(c / (Real.log N + Real.log (T + 2))) * Real.log x)) *
        norm ((1 : Complex) / symmetricCompletedZeroValue p) := by
    have hGap := retainedCriticalZero_re_le_cutoff hc hN hchi hPrimitive hData e hChoice hp
    have h := BombieriVinogradov.ComplexAnalysis.norm_real_cpow_div_le_exp_gap_mul_reciprocal
      hxReal hGap
    simpa only [Complex.ofReal_natCast] using h
  rw [truncatedCriticalZeroSum_eq_sum_symmetricCompletedZeroValue]
  calc
    norm (Finset.sum (retainedCriticalZeroIndices chi T e)
        (fun p => (x : Complex) ^ symmetricCompletedZeroValue p /
          symmetricCompletedZeroValue p)) <=
      Finset.sum (retainedCriticalZeroIndices chi T e)
        (fun p => norm ((x : Complex) ^ symmetricCompletedZeroValue p /
          symmetricCompletedZeroValue p)) := norm_sum_le _ _
    _ <= Finset.sum (retainedCriticalZeroIndices chi T e)
        (fun p => ((x : Real) *
          Real.exp (-(c / (Real.log N + Real.log (T + 2))) * Real.log x)) *
            norm ((1 : Complex) / symmetricCompletedZeroValue p)) :=
      Finset.sum_le_sum (fun p hp => hTerm p hp)
    _ = ((x : Real) *
          Real.exp (-(c / (Real.log N + Real.log (T + 2))) * Real.log x)) *
        Finset.sum (retainedCriticalZeroIndices chi T e)
          (fun p => norm ((1 : Complex) / symmetricCompletedZeroValue p)) :=
      (Finset.mul_sum (retainedCriticalZeroIndices chi T e)
        (fun p => norm ((1 : Complex) / symmetricCompletedZeroValue p))
        ((x : Real) *
          Real.exp (-(c / (Real.log N + Real.log (T + 2))) * Real.log x))).symm

end BombieriVinogradov.SiegelWalfisz
