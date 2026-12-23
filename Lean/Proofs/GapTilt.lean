module
public import GapRenewalCharge
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section


/-! Use both necessary conditions on a low failure. The growth
factor fits within the original profile exponential. -/
namespace PrimeWindows.Gap.Renewal
open Real MeasureTheory Set
noncomputable section






theorem cap_exp : 34*1.04*exp 21.3375839 ≤ 65360000000 := by
  have a := Real.exp_bound' (by norm_num : (0:ℝ) ≤ 0.3375839) (by norm_num) (by decide : 0 < 8)
  norm_num [Finset.sum_range_succ,Nat.factorial] at a
  rw [show (21.3375839:ℝ) = (21:ℕ)*(1:ℝ)+0.3375839 by norm_num,
    Real.exp_add,Real.exp_nat_mul]
  have h : exp 1 ^ 21 ≤ (2.718281829:ℝ)^21 :=
    pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_one_lt_d9.le.trans (by norm_num)) _
  have c := mul_le_mul h a (exp_pos _).le (by positivity)
  linarith only [c]


theorem geometric :
    exp (-(1/25)) ≤ 960789439152326/10^15 ∧ 1-exp (-(1/25)) ≤ 39210560847679/10^15 := by
  have t := Real.exp_bound (by norm_num : |-(1/25:ℝ)| ≤ 1) (by decide : 0 < 10)
  norm_num [Finset.sum_range_succ,Nat.factorial] at t
  constructor <;> linarith only [abs_le.mp t |>.1,abs_le.mp t |>.2]

#print axioms cap_exp
#print axioms geometric

end
end PrimeWindows.Gap.Renewal
