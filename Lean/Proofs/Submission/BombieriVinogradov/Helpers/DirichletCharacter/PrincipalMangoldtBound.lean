module
public import Submission.BombieriVinogradov.Definitions.VaughanMeanValue
public import Submission.BombieriVinogradov.Definitions.WeightedBombieriVinogradov
public import Submission.BombieriVinogradov.Helpers.ArithmeticFunction.NonCoprimeMangoldtBound
public import Submission.BombieriVinogradov.Helpers.ComplexAnalysis.WeightedMangoldtCast
public import Submission.BombieriVinogradov.Helpers.DirichletCharacter.PrincipalSumDifference
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Complex.Basic
public import Mathlib.Data.Complex.BigOperators
public import Mathlib.Data.Finset.Filter
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.Interval.Finset.Nat

@[expose] public section


/-!
# Logarithmic correction for the principal Mangoldt twist

The missing Euler factors contribute only the von Mangoldt mass
at indices not coprime to the modulus. The global center is unchanged.
-/
set_option autoImplicit false

namespace BombieriVinogradov.DirichletCharacter

theorem norm_psiGlobal_sub_principal_le_log_mul_log
    {N x : Nat} [NeZero N] (hx : 0 < x) :
    norm ((WeightedBombieriVinogradov.psiGlobal x : Complex) -
      VaughanMeanValue.psiCharacterSum x N (1 : _root_.DirichletCharacter Complex N)) <=
        Real.log N * Real.log x / Real.log (2 : Real) := by
  rw [WeightedBombieriVinogradov.ofReal_psiGlobal, VaughanMeanValue.psiCharacterSum,
    sum_sub_principal_eq_sum_filter, <- Complex.ofReal_sum]
  rw [Complex.norm_of_nonneg
    (Finset.sum_nonneg (fun _ _ => ArithmeticFunction.vonMangoldt_nonneg))]
  exact nonCoprimeMangoldtSum_le_log_mul_log (NeZero.ne N) hx

end BombieriVinogradov.DirichletCharacter
