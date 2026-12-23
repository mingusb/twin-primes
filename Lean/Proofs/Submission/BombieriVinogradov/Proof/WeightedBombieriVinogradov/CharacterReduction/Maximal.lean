module
public import Submission.BombieriVinogradov.Definitions.PrimitiveMaximalSum
public import Submission.BombieriVinogradov.Definitions.WeightedDiscrepancy
public import Submission.BombieriVinogradov.Proof.WeightedBombieriVinogradov.CharacterReduction.MaximalPointwise
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.Units.Defs
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.Divisors
public import Mathlib.Order.ConditionallyCompleteLattice.Indexed
public import Mathlib.Order.SetNotation

@[expose] public section


/-!
# Maximal discrepancy bounded by primitive conductor weights

Take both suprema in the endpoint-uniform primitive character reduction.
The finite endpoint type includes zero and the global centering is unchanged.
-/

set_option autoImplicit false

namespace BombieriVinogradov.WeightedBombieriVinogradov

/-- The primitive conductor bound is uniform over both maxima in the discrepancy. -/
theorem maximalWeightedDiscrepancy_le_primitive
    {X : Real} {N : Nat} [NeZero N] (hX : 2 <= X) :
    maximalWeightedDiscrepancy X N <=
      Finset.sum N.divisors (nonprincipalPrimitiveMaximalSum X) / (N.totient : Real) +
        Real.log N * Real.log X / Real.log (2 : Real) := by
  unfold maximalWeightedDiscrepancy
  exact ciSup_le (fun a => ciSup_le (fun y =>
    abs_psiProgression_sub_psiGlobal_div_totient_le_maximal_primitive
      a hX (Nat.le_of_lt_succ y.isLt)))

end BombieriVinogradov.WeightedBombieriVinogradov
