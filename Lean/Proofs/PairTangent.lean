module
public import Export

@[expose] public section


/-! Reprice the omitted rectangle with a linear lower bound.  The value
at the centre integrates exactly, since the affine terms have zero mean.
No new distribution hypothesis is used in this comparison. -/
namespace Calculator.PairTangent
open PrimeWindows PrimeWindows.PairBand MeasureTheory Set
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 5400

/-- Four-term AM-GM, with a signed fourth term allowed. -/
theorem tangent {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    (4-a-b-c)*(a*b*c) ≤ 1 := by
  let d := 4-a-b-c
  change d * (a*b*c) ≤ 1
  by_cases hd : 0 ≤ d
  · have h₁ : a*b ≤ ((a+b)/2)^2 := by linarith [sq_nonneg (a-b)]
    have h₂ : c*d ≤ ((c+d)/2)^2 := by linarith [sq_nonneg (c-d)]
    have h₃ : (a+b)/2*((c+d)/2) ≤ 1 := by
      unfold d
      nlinarith [sq_nonneg (a+b-2)]
    calc
      d * (a*b*c) = a*b*(c*d) := by ring
      _ ≤ ((a+b)/2)^2 * ((c+d)/2)^2 :=
        mul_le_mul h₁ h₂ (by positivity) (by positivity)
      _ = ((a+b)/2*((c+d)/2))^2 := (mul_pow _ _ _).symm
      _ ≤ 1 := by nlinarith [sq_nonneg (a+b),show 0 ≤ (a+b)/2*((c+d)/2) by positivity]
  · exact le_trans (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hd) (by positivity)) zero_le_one



theorem lin_int (a b c d : ℝ) (h : a ≤ b) :
    ∫ x in Icc a b, (c*x+d) = (b-a)*(c*((a+b)/2)+d) := by
  have lin : IntegrableOn (fun x : ℝ => c*x) (Icc a b) volume :=
    (continuous_const.mul continuous_id).continuousOn.integrableOn_compact isCompact_Icc
  have cst : IntegrableOn (fun _ : ℝ => d) (Icc a b) volume :=
    continuous_const.continuousOn.integrableOn_compact isCompact_Icc
  rw [integral_add lin cst,integral_const_mul,setIntegral_const,Real.volume_real_Icc,
    max_eq_left (sub_nonneg.mpr h),smul_eq_mul,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le h,integral_id]
  ring



open PrimeWindows.Benchmark PrimeWindows.Benchmark.Overlap SieveDigits Real Filter




end
end Calculator.PairTangent
