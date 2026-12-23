module
public import Submission.BombieriVinogradov.Definitions.CharacterSums
public import Submission.BombieriVinogradov.Definitions.VaughanMeanValue
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Finset.Erase
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Real.Basic
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.Interval.Finset.Nat

@[expose] public section


/-!
# Primitive nonprincipal maximal character weights

The nonnegative weight at each conductor excludes the principal character.
Its mean retains the reciprocal totient, rather than Vaughan's conductor factor.
-/

set_option autoImplicit false
open scoped Classical

namespace BombieriVinogradov.WeightedBombieriVinogradov

/-- Sum of maximal character norms over the nonprincipal primitive characters. -/
noncomputable def nonprincipalPrimitiveMaximalSum (X : Real) (q : Nat) : Real :=
  Finset.sum ((LargeSieve.primitiveCharacters q).erase 1)
    (fun chi => VaughanMeanValue.maximalPsiNorm X chi)

/-- The primitive nonprincipal maximal mean with reciprocal-totient weights. -/
noncomputable def primitiveConductorMean (X : Real) (Q : Nat) : Real :=
  Finset.sum (Finset.Icc 1 Q)
    (fun d => nonprincipalPrimitiveMaximalSum X d / (d.totient : Real))

end BombieriVinogradov.WeightedBombieriVinogradov
