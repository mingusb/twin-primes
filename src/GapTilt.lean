import GapRenewalCharge
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Use both necessary conditions on a low failure. The growth
factor fits within the original profile exponential. -/
namespace PrimeWindows.Gap.Renewal
open Real MeasureTheory Set
noncomputable section


def rate : ℝ := 12.95
def switch (t u y : ℝ) := Real.exp (rate*t-15*u/y)

theorem discount {s u y : ℝ}
    (retained : 0.228758 ≤ s) (pos : 0 < y) (small : u ≤ 1.62*y) :
    21.3375839 ≥ 15*u/y-rate*s := by
  have b : 15*u/y ≤ 24.3 := (div_le_iff₀ pos).mpr (by linarith only [small])
  unfold rate
  linarith only [b,retained]

theorem failure {s u y : ℝ}
    (retained : 0.228758 ≤ s) (pos : 0 < y) (small : u ≤ 1.62*y) :
    1 ≤ exp 21.3375839 * switch s u y := by
  unfold switch
  rw [← Real.exp_add]
  exact Real.one_le_exp (by linarith only [discount retained pos small])

theorem whole {ι : Type*} (S : Finset ι) (t u : ι → ℝ) {y : ℝ}
    (retained : 0.228758 ≤ ∑ i ∈ S, t i) (pos : 0 < y)
    (small : (∑ i ∈ S, u i) ≤ 1.62*y) :
    1 ≤ exp 21.3375839 * ∏ i ∈ S, switch (t i) (u i) y := by
  have a := failure retained pos small
  unfold switch at *
  rw [Finset.mul_sum,Finset.mul_sum,Finset.sum_div,← Finset.sum_sub_distrib,Real.exp_sum] at a
  exact a

theorem cap_exp : 34*1.04*exp 21.3375839 ≤ 65360000000 := by
  have a := Real.exp_bound' (by norm_num : (0:ℝ) ≤ 0.3375839) (by norm_num) (by decide : 0 < 8)
  norm_num [Finset.sum_range_succ,Nat.factorial] at a
  rw [show (21.3375839:ℝ) = (21:ℕ)*(1:ℝ)+0.3375839 by norm_num,
    Real.exp_add,Real.exp_nat_mul]
  have h : exp 1 ^ 21 ≤ (2.718281829:ℝ)^21 :=
    pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_one_lt_d9.le.trans (by norm_num)) _
  have c := mul_le_mul h a (exp_pos _).le (by positivity)
  linarith only [c]

theorem rational_part (r t : ℝ) (l : 0 ≤ t) :
    exp (rate*t) * (r * exp (-12.950966720631120*t/2))^2 ≤ r^2 := by
  rw [mul_pow,mul_left_comm, sq (exp _),← Real.exp_add,← Real.exp_add]
  exact mul_le_of_le_one_right (sq_nonneg _)
    (Real.exp_le_one_iff.mpr (by unfold rate; linarith only [l]))

theorem geometric :
    exp (-(1/25)) ≤ 960789439152326/10^15 ∧ 1-exp (-(1/25)) ≤ 39210560847679/10^15 := by
  have t := Real.exp_bound (by norm_num : |-(1/25:ℝ)| ≤ 1) (by decide : 0 < 10)
  norm_num [Finset.sum_range_succ,Nat.factorial] at t
  constructor <;> linarith only [abs_le.mp t |>.1,abs_le.mp t |>.2]

#print axioms whole
#print axioms cap_exp
#print axioms rational_part
#print axioms geometric

end
end PrimeWindows.Gap.Renewal
