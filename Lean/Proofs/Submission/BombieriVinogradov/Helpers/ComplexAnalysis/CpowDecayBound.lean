module
public import Mathlib.Algebra.Group.Defs
public import Mathlib.Algebra.Order.GroupWithZero.Defs
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.Normed.Group.Defs
public import Mathlib.Analysis.Normed.Ring.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Complex.Basic
public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section


/-!
# Complex-power decay from a real-part gap

A gap below real part one contributes an explicit exponential factor.
The quotient estimate also includes zero through totalized division.
-/
set_option autoImplicit false

namespace BombieriVinogradov.ComplexAnalysis

theorem norm_real_cpow_div_le_exp_gap_mul_reciprocal
    {y delta : Real} (hy : 1 <= y) {s : Complex} (hs : s.re <= 1 - delta) :
    norm ((y : Complex) ^ s / s) <=
      (y * Real.exp (-delta * Real.log y)) * norm ((1 : Complex) / s) := by
  have hyPos : 0 < y := lt_of_lt_of_le zero_lt_one hy
  have hExponent : Real.log y * s.re <= Real.log y * (1 - delta) :=
    mul_le_mul_of_nonneg_left hs (Real.log_nonneg hy)
  have hPower : norm ((y : Complex) ^ s) <= y * Real.exp (-delta * Real.log y) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hyPos, Real.rpow_def_of_pos hyPos]
    calc
      Real.exp (Real.log y * s.re) <= Real.exp (Real.log y * (1 - delta)) :=
        Real.exp_le_exp.mpr hExponent
      _ = y * Real.exp (-delta * Real.log y) := by
        have hIdentity : Real.log y * (1 - delta) =
            Real.log y + (-delta * Real.log y) := by ring
        rw [hIdentity, Real.exp_add, Real.exp_log hyPos]
  calc
    norm ((y : Complex) ^ s / s) =
        norm ((y : Complex) ^ s) * norm ((1 : Complex) / s) := by
      rw [div_eq_mul_inv, norm_mul, one_div]
    _ <= (y * Real.exp (-delta * Real.log y)) * norm ((1 : Complex) / s) :=
      mul_le_mul_of_nonneg_right hPower (by positivity)

end BombieriVinogradov.ComplexAnalysis
