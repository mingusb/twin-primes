module
public import Submission.BombieriVinogradov.Definitions.WeightedBombieriVinogradov
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Order.Interval.Finset.Nat

@[expose] public section


/-!
# Empty-endpoint Mangoldt sums

Both global and residue-class sums vanish at the natural endpoint zero.
-/
set_option autoImplicit false

namespace BombieriVinogradov.WeightedBombieriVinogradov

theorem psiGlobal_zero : psiGlobal 0 = 0 := by
  simp [psiGlobal]

theorem psiProgression_zero (N : Nat) (a : ZMod N) : psiProgression 0 N a = 0 := by
  simp [psiProgression]

end BombieriVinogradov.WeightedBombieriVinogradov
