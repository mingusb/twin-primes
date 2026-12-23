module
public import Submission.BombieriVinogradov.Assembly.SiegelWalfisz.CharacterEstimate.PrimitiveZeroSum
public import Submission.BombieriVinogradov.Proof.SiegelWalfisz.CharacterEstimate.SelectedZeroSumScale
public import Submission.BombieriVinogradov.Proof.SiegelWalfisz.ExplicitFormula.Definitions
public import Submission.BombieriVinogradov.Proof.SiegelWalfisz.ExplicitFormula.Exceptional.ZeroFreeData
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.Normed.Group.Defs
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Complex.Basic
public import Mathlib.Data.Real.Basic
public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.Tactic.Positivity

@[expose] public section


/-!
# Uniform retained-zero decay at the square-root-log height

The reciprocal bound chooses its constant before all character data.
The selected contour height and logarithmic absorption preserve that order.
-/
set_option autoImplicit false

namespace BombieriVinogradov.SiegelWalfisz

theorem exists_norm_truncatedCriticalZeroSum_selectedHeight_le_exp
    {c a : Real} (hc : 0 < c) (ha : 0 < a) (hRate : 2 * a <= c / 4) :
    exists K : Real, And (0 < K)
      (forall {N : Nat} [NeZero N], 3 <= N ->
        forall {chi : DirichletCharacter Complex N},
          Ne chi 1 -> DirichletCharacter.IsPrimitive chi ->
          ExplicitFormulaZeroFreeData c chi ->
          forall (e : Option Complex), IsExceptionalZeroChoice c chi e ->
            forall {x : Nat}, 3 <= x ->
              (N : Real) <= Real.exp (Real.sqrt (Real.log x)) ->
                norm (truncatedCriticalZeroSum chi x
                  (Real.exp (Real.sqrt (Real.log x))) e) <=
                  K * ((x : Real) * Real.exp (-(a * Real.sqrt (Real.log x))))) := by
  choose K0 hK0Pos hK0 using exists_norm_truncatedCriticalZeroSum_le_exp_gap_mul_log_sq hc
  refine Exists.intro (32 * K0 / a ^ 2) (And.intro (by positivity) ?_)
  intro N inst hN chi hchi hPrimitive hData e hChoice x hx hModulus
  have hxOne : 1 <= x := by omega
  have hHeight : 0 < Real.exp (Real.sqrt (Real.log x)) := Real.exp_pos _
  have hRaw := hK0 hN hchi hPrimitive hData e hChoice hxOne hHeight
  exact hRaw.trans (selectedZeroSumScale_le_exp hK0Pos.le hc ha hRate hN hx hModulus)

end BombieriVinogradov.SiegelWalfisz
