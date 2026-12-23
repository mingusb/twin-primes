import GapTiltColumns

/-! Account for the extra exponential on a coordinate absent from
the projection. The three integrals correspond to the atom, the
initial density interval and the remaining interval, respectively. -/
namespace PrimeWindows.Gap.Renewal.Omitted
open Real MeasureTheory
noncomputable section

theorem small_exp : exp (12.95*0.014) ≤ 1.2 := by
  have h := Real.exp_bound' (by norm_num : (0:ℝ) ≤ 0.1813) (by norm_num) (by decide : 0 < 7)
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  rw [show (12.95*0.014:ℝ) = 0.1813 by norm_num]
  linarith only [h]

theorem large_exp : exp (12.95*0.2866) ≤ 41 := by
  have a := Real.exp_bound' (by norm_num : (0:ℝ) ≤ 0.71147) (by norm_num) (by decide : 0 < 9)
  norm_num [Finset.sum_range_succ,Nat.factorial] at a
  rw [show (12.95*0.2866:ℝ) = (3:ℕ)*(1:ℝ)+0.71147 by norm_num,
    Real.exp_add,Real.exp_nat_mul]
  have h : exp 1 ^ 3 ≤ (2.718281829:ℝ)^3 :=
    pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_one_lt_d9.le.trans (by norm_num)) _
  have c := mul_le_mul h a (exp_pos _).le (by positivity)
  linarith only [c]

def band (x : ℝ) := ∫ t in (0:ℝ)..x, exp (12.95*t)

theorem value (x : ℝ) : band x = (exp (12.95*x)-1)/12.95 := by
  unfold band
  rw [intervalIntegral.integral_comp_mul_left Real.exp (by norm_num : (12.95:ℝ) ≠ 0),
    integral_exp,smul_eq_mul,mul_zero,Real.exp_zero]
  ring

theorem projection_cap {y : ℝ} (h : y ≤ 0.007) :
    y/(15-12.95*y)+(0.418*band (2*y)+0.582*band 0.2866)/15 ≤ 0.121 := by
  have a : y/(15-12.95*y) ≤ 0.007/14.9 := by
    apply (div_le_iff₀ (by linarith only [h] : 0 < 15-12.95*y)).mpr
    linarith only [h]
  have z : exp (12.95*(2*y)) ≤ 1.2 :=
    (Real.exp_le_exp.mpr (by linarith only [h] : 12.95*(2*y) ≤ 12.95*0.014)).trans small_exp
  rw [value,value]
  have basic (a b c : ℝ) (e : a ≤ 0.007/14.9) (f : b ≤ 1.2) (g : c ≤ 41) :
      a+(0.418*((b-1)/12.95)+0.582*((c-1)/12.95))/15 ≤ 0.121 := by
    rw [show (0.007/14.9:ℝ) = 7/14900 by norm_num] at e
    rw [show (b-1)/12.95 = 20*(b-1)/259 by ring,
      show (c-1)/12.95 = 20*(c-1)/259 by ring]
    linarith only [e,f,g]
  exact basic _ _ _ a z large_exp

theorem count {same diff s t : ℝ} (hs : same ≤ 0.2866*s^2)
    (hd : diff ≤ 1.04*0.121*t^2) :
    same+33*diff ≤ (28660*s^2+415272*t^2)/10^5 := by
  linarith only [hs,hd]

#print axioms projection_cap
#print axioms count

end
end PrimeWindows.Gap.Renewal.Omitted
