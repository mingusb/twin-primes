module
public import TiltColumn
public import GapOmitted

@[expose] public section


namespace PrimeWindows.Gap.Renewal.Buchstab
open Real Set MeasureTheory Filter
noncomputable section
set_option maxHeartbeats 1150000

theorem atom_price {y : ℝ} (hy : 0 < y) (lo : y ≤ 0.007) :
    (∫ t in (0:ℝ)..0.2866, exp (12.95*t) * kernel (t/y)) ≤ y/(15-12.95*y) := by
  let a := (12.95*y-15)/y
  have e : a < 0 := div_neg_of_neg_of_pos (by linarith) hy
  have u : (fun t => exp (12.95*t)*kernel (t/y)) = fun t => exp (a*t) := by
    funext t
    rw [kernel,← exp_add]
    congr 1
    unfold a
    field_simp
    ring
  rw [u,intervalIntegral.integral_comp_mul_left Real.exp e.ne,
    integral_exp,smul_eq_mul,mul_zero,exp_zero]
  have h : a⁻¹ * (exp (a*0.2866)-1) ≤ a⁻¹ * (-1) :=
    mul_le_mul_of_nonpos_left (by linarith only [exp_pos (a*0.2866)]) (inv_nonpos.mpr e.le)
  apply h.trans_eq
  dsimp [a]
  rw [inv_div,mul_neg_one,← div_neg_eq_neg_div,neg_sub]

theorem bound_short {y : ℝ} (hy : 0 < y) (t : ℝ) :
    smooth (t/y) ≤ 1/15 := by
  by_cases q : y ≤ t
  · rw [rep hy q]
    exact short density_law ((one_le_div hy).mpr q) (present y t)
  rw [smooth,max_eq_left ((div_le_one hy).mpr (le_of_not_ge q)),intervalIntegral.integral_same,
    mul_zero]
  norm_num

theorem bound_long {y t : ℝ} (hy : 0 < y) (p : 2*y ≤ t) :
    smooth (t/y) ≤ 0.582/15 := by
  rw [rep hy (by linarith : y ≤ t)]
  exact long density_law ((le_div_iff₀ hy).mpr p) (present y t)

def other (y t : ℝ) := exp (12.95*t) * smooth (t/y)

theorem weighted_cap {y a b k : ℝ} (ab : a ≤ b)
    (q : ∀ t ∈ Icc a b, smooth (t/y) ≤ k) :
    (∫ t in a..b, other y t) ≤ (Omitted.band b - Omitted.band a)*k := by
  have c : Continuous (fun t : ℝ => exp (12.95*t)) := by fun_prop
  have d : Continuous (other y) := c.mul (cont.comp (continuous_id.div_const _))
  have t := intervalIntegral.integral_mono_on ab (d.intervalIntegrable (μ:=volume) _ _)
    ((c.mul (continuous_const (y:=k))).intervalIntegrable _ _)
    (fun s m => mul_le_mul_of_nonneg_left (q s m) (exp_pos _).le)
  unfold Omitted.band
  rw [← intervalIntegral.integral_add_adjacent_intervals (c.intervalIntegrable (μ:=volume) 0 a)
    (c.intervalIntegrable a b),add_sub_cancel_left,← intervalIntegral.integral_mul_const]
  exact t
#print axioms atom_price
#print axioms weighted_cap

end
end PrimeWindows.Gap.Renewal.Buchstab
