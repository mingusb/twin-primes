module
public import Submission.BombieriVinogradov.Assembly.SiegelWalfisz.ExplicitFormula.RetainedBandSumBound
public import Submission.BombieriVinogradov.Proof.SiegelWalfisz.CharacterEstimate.WeightedZeroSum
public import Submission.BombieriVinogradov.Proof.SiegelWalfisz.ExplicitFormula.Definitions
public import Submission.BombieriVinogradov.Proof.SiegelWalfisz.ExplicitFormula.Exceptional.ZeroFreeData
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Algebra.Order.GroupWithZero.Defs
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.Normed.Group.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Complex.Basic
public import Mathlib.Data.Nat.Cast.Order.Basic
public import Mathlib.Data.Real.Basic
public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.Tactic.Ring

@[expose] public section


/-!
# Uniform primitive retained-zero decay

The reciprocal-zero constant is chosen before every modulus, character,
argument, cutoff and faithful exceptional choice.
-/
set_option autoImplicit false

namespace BombieriVinogradov.SiegelWalfisz

theorem exists_norm_truncatedCriticalZeroSum_le_exp_gap_mul_log_sq
    {c : Real} (hc : 0 < c) :
    exists K : Real, And (0 < K)
      (forall {N : Nat} [NeZero N], 3 <= N ->
        forall {chi : DirichletCharacter Complex N},
          Ne chi 1 -> DirichletCharacter.IsPrimitive chi ->
          ExplicitFormulaZeroFreeData c chi ->
          forall (e : Option Complex), IsExceptionalZeroChoice c chi e ->
            forall {x : Nat}, 1 <= x -> forall {T : Real}, 0 < T ->
              norm (truncatedCriticalZeroSum chi x T e) <=
                K * ((x : Real) *
                  Real.exp (-(c / (Real.log N + Real.log (T + 2))) * Real.log x)) *
                    (Real.log N + Real.log (((Nat.ceil T : Nat) : Real) + 2)) ^ 2) := by
  choose K hKPos hK using exists_sum_norm_one_div_retainedCriticalZeroIndices_le hc
  refine Exists.intro K (And.intro hKPos ?_)
  intro N inst hN chi hchi hPrimitive hData e hChoice x hx T hT
  have hDecay := norm_truncatedCriticalZeroSum_le_exp_gap_mul_reciprocal_sum
    hc hN hchi hPrimitive hData e hChoice hx T
  have hReciprocal := hK hN hchi hPrimitive
    hData.regularGap hData.realUnique e hChoice T hT
  have hFactor : 0 <= (x : Real) *
      Real.exp (-(c / (Real.log N + Real.log (T + 2))) * Real.log x) :=
    mul_nonneg (Nat.cast_nonneg x) (Real.exp_pos _).le
  have hBound := hDecay.trans (mul_le_mul_of_nonneg_left hReciprocal hFactor)
  calc
    norm (truncatedCriticalZeroSum chi x T e) <=
        ((x : Real) *
          Real.exp (-(c / (Real.log N + Real.log (T + 2))) * Real.log x)) *
            (K * (Real.log N + Real.log (((Nat.ceil T : Nat) : Real) + 2)) ^ 2) := hBound
    _ = K * ((x : Real) *
          Real.exp (-(c / (Real.log N + Real.log (T + 2))) * Real.log x)) *
            (Real.log N + Real.log (((Nat.ceil T : Nat) : Real) + 2)) ^ 2 := by ring

end BombieriVinogradov.SiegelWalfisz
