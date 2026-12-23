module
public import Submission.BombieriVinogradov.Assembly.SiegelWalfisz.SmallModuli.ExceptionalDecay
public import Submission.BombieriVinogradov.Proof.SiegelWalfisz.CharacterEstimate.UniformData
public import Submission.BombieriVinogradov.Proof.SiegelWalfisz.ExplicitFormula.Definitions
public import Submission.BombieriVinogradov.Proof.SiegelWalfisz.ExplicitFormula.Exceptional.FaithfulChoice
public import Submission.BombieriVinogradov.Proof.SiegelWalfisz.SmallModuli.ModulusRange
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Complex.Basic
public import Mathlib.Data.Real.Basic
public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.Tactic.Choose
public import Mathlib.Tactic.Ring

@[expose] public section


/-!
# Uniform character bound in the large-height small-modulus range

The faithful exceptional term is removed at the already fixed rate.
Its coefficient is chosen before the character and endpoint.
-/
set_option autoImplicit false

namespace BombieriVinogradov.SiegelWalfisz

theorem exists_largeHeight_character_bound
    {c a C A : Real} (hUniform : CharacterEstimateData c a C) (hA : 0 < A) :
    exists K : Real, And (0 < K)
      (forall {N : Nat} [NeZero N] (chi : _root_.DirichletCharacter Complex N),
        Ne chi 1 -> forall {x : Nat}, 3 <= x ->
          (N : Real) <= (Real.log x) ^ A ->
            16 * A ^ 2 <= Real.sqrt (Real.log x) ->
              norm (characterChebyshevSum x chi) <=
                (C + K) * ((x : Real) * Real.exp (-(a * Real.sqrt (Real.log x))))) := by
  classical
  choose K hK hExceptional using
    exists_norm_exceptionalContribution_le_polylog_decay hUniform.a_pos.le hA
  refine Exists.intro K (And.intro hK ?_)
  intro N inst chi hchi x hx hMod hHeight
  choose e hChoice using exists_faithfulExceptionalChoice c chi
  have hxTwo : 2 <= x := Nat.le_trans (by decide) hx
  have hMain := hUniform.estimate hchi hx
    (modulus_le_exp_sqrtLog_of_large hA.le hx hMod hHeight) e hChoice
  have hError := hExceptional chi hchi (hUniform.zeroFree chi hchi)
    hxTwo hMod e hChoice
  calc
    norm (characterChebyshevSum x chi) =
        norm ((characterChebyshevSum x chi + exceptionalZeroContribution x e) -
          exceptionalZeroContribution x e) := by
      congr 1
      ring
    _ <= norm (characterChebyshevSum x chi + exceptionalZeroContribution x e) +
        norm (exceptionalZeroContribution x e) := norm_sub_le _ _
    _ <= C * ((x : Real) * Real.exp (-(a * Real.sqrt (Real.log x)))) +
        K * ((x : Real) * Real.exp (-(a * Real.sqrt (Real.log x)))) :=
      add_le_add hMain hError
    _ = (C + K) * ((x : Real) * Real.exp (-(a * Real.sqrt (Real.log x)))) := by ring

end BombieriVinogradov.SiegelWalfisz
