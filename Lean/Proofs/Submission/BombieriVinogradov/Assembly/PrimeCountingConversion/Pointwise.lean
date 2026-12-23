module
public import Submission.BombieriVinogradov.Definitions.Statement
public import Submission.BombieriVinogradov.Definitions.WeightedDiscrepancy
public import Submission.BombieriVinogradov.Proof.PrimeCountingConversion.PrimeCountBridge
public import Submission.BombieriVinogradov.Proof.PrimeCountingConversion.PrimeNatDiscrepancy
public import Mathlib.Algebra.Group.Units.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.ZMod.Units
public import Mathlib.Tactic.NormNum

@[expose] public section


/-!
# Public pointwise prime discrepancy

The finite natural-count estimate is transferred to the exact public real-cutoff
prime-counting definition.
-/

set_option autoImplicit false

namespace BombieriVinogradov.PrimeCountingConversion

/-- The public prime discrepancy is bounded by the weighted maximum and prime powers. -/
theorem primeDiscrepancy_le {X : Real} {q : Nat}
    (a : Units (ZMod q)) (hX : 3 <= X) (hq : 1 <= q) :
    primeDiscrepancy X q a <=
      (WeightedBombieriVinogradov.maximalWeightedDiscrepancy X q +
        4 * Real.sqrt X * Real.log X) / Real.log (2 : Real) := by
  have hXNonneg : 0 <= X := le_trans (by norm_num) hX
  have hBound := primeNatDiscrepancy_le a hX hq
  rw [primeProgressionNat_eq_primeCountingZMod hXNonneg q (a : ZMod q),
    primeGlobalNat_eq_primeCounting] at hBound
  simpa only [primeDiscrepancy, primeCounting, pi] using hBound

end BombieriVinogradov.PrimeCountingConversion
