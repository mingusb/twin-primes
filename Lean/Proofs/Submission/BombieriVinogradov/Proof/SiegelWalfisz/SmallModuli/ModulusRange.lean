module
public import Submission.BombieriVinogradov.Helpers.RealAnalysis.PowerExponentialCutoff
public import Submission.BombieriVinogradov.Helpers.RealAnalysis.SqrtLogHeight
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Cast.Order.Basic
public import Mathlib.Data.Real.Basic

@[expose] public section


/-!
# Inclusion of the large-height small-modulus range

The explicit cutoff ensures that the polylogarithmic modulus bound
is within the range of the uniform exceptional character estimate.
-/
set_option autoImplicit false

namespace BombieriVinogradov.SiegelWalfisz

theorem modulus_le_exp_sqrtLog_of_large
    {A : Real} (hA : 0 <= A) {N x : Nat} (hx : 3 <= x)
    (hMod : (N : Real) <= (Real.log x) ^ A)
    (hThreshold : 16 * A ^ 2 <= Real.sqrt (Real.log x)) :
    (N : Real) <= Real.exp (Real.sqrt (Real.log x)) := by
  have hxReal : (3 : Real) <= (x : Real) := Nat.cast_le.mpr hx
  have hGeometry := BombieriVinogradov.RealAnalysis.sqrtLog_height_bounds hxReal
  have hCutoff := BombieriVinogradov.RealAnalysis.sq_rpow_le_exp_of_large
    hA hGeometry.1 hThreshold
  have hPower : (Real.log x) ^ A <= Real.exp (Real.sqrt (Real.log x)) := by
    simpa only [hGeometry.2.1] using hCutoff
  exact hMod.trans hPower

end BombieriVinogradov.SiegelWalfisz
