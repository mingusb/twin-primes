module
public import Submission.BombieriVinogradov.Definitions.WeightedBombieriVinogradov
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.Units.Defs
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Order.SetNotation

@[expose] public section


/-!
# Maximal globally centered Mangoldt discrepancy

Take the supremum over reduced residue classes and all natural endpoints
through the real cutoff, then sum over positive moduli. Endpoint zero is included.
-/

set_option autoImplicit false

namespace BombieriVinogradov.WeightedBombieriVinogradov

/-- The maximum centered weighted discrepancy over reduced classes and endpoints. -/
noncomputable def maximalWeightedDiscrepancy (X : Real) (q : Nat) : Real :=
  iSup (fun a : Units (ZMod q) => iSup (fun y : Fin (Nat.floor X + 1) =>
    abs (psiProgression y.val q (a : ZMod q) - psiGlobal y.val / (q.totient : Real))))

/-- The averaged maximal weighted discrepancy over the positive moduli up to Q. -/
noncomputable def averageWeightedDiscrepancy (X : Real) (Q : Nat) : Real :=
  Finset.sum (Finset.Icc 1 Q) (maximalWeightedDiscrepancy X)

end BombieriVinogradov.WeightedBombieriVinogradov
