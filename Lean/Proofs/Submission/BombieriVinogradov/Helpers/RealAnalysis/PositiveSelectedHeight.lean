module
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.NormNum

@[expose] public section


/-!
# Positive selected-height geometry
-/

set_option autoImplicit false

namespace BombieriVinogradov.RealAnalysis

theorem abs_eq_self_of_two_le_of_le
    {T Tprime : Real} (hT : 2 <= T) (hLower : T <= Tprime) :
    abs Tprime = Tprime := by
  exact abs_of_nonneg
    ((by norm_num : (0 : Real) <= 2).trans (hT.trans hLower))

theorem abs_neg_eq_self_of_two_le_of_le
    {T Tprime : Real} (hT : 2 <= T) (hLower : T <= Tprime) :
    abs (-Tprime) = Tprime := by
  rw [abs_neg]
  exact abs_eq_self_of_two_le_of_le hT hLower


end BombieriVinogradov.RealAnalysis
