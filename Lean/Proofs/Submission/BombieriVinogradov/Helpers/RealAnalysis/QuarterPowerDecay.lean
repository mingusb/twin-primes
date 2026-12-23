module
public import Submission.BombieriVinogradov.Helpers.RealAnalysis.QuadraticExponentialAbsorption
public import Submission.BombieriVinogradov.Helpers.RealAnalysis.QuarterPowerFactorization
public import Submission.BombieriVinogradov.Helpers.RealAnalysis.SqrtLogHeight
public import Mathlib.Algebra.Order.GroupWithZero.Defs
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section


/-!
# Exponential decay of the secondary source remainder

The exact quarter-power factorization reduces the complete real
source term to the proved quadratic exponential bound.
-/
set_option autoImplicit false

namespace BombieriVinogradov.RealAnalysis

theorem quarterPower_log_le_secondary_decay
    {x a : Real} (hx : 3 <= x) (ha : a <= (1 / 2 : Real)) :
    x ^ (1 / 4 : Real) * Real.log x <=
      32 * (x * Real.exp (-(a * Real.sqrt (Real.log x)))) := by
  have hxPos : 0 < x := by linarith
  have hGeometry := sqrtLog_height_bounds hx
  have hBound := sq_mul_exp_quadratic_le_thirty_two ha hGeometry.1
  calc
    x ^ (1 / 4 : Real) * Real.log x =
        (x * Real.exp (-(a * Real.sqrt (Real.log x)))) *
          ((Real.sqrt (Real.log x)) ^ 2 *
            Real.exp (-(3 / 4 : Real) * (Real.sqrt (Real.log x)) ^ 2 +
              a * Real.sqrt (Real.log x))) :=
      quarterPower_log_factorization hxPos hGeometry.2.1
    _ <= (x * Real.exp (-(a * Real.sqrt (Real.log x)))) * 32 :=
      mul_le_mul_of_nonneg_left hBound (by positivity)
    _ = 32 * (x * Real.exp (-(a * Real.sqrt (Real.log x)))) := by ring

end BombieriVinogradov.RealAnalysis
