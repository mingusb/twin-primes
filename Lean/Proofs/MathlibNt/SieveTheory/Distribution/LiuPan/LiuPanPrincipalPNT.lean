module
public import MathlibNt.AnalyticNumberTheory.LargeSieve.FourFactorUnconditionalEndpoints
public import MathlibNt.Analysis.LogPowerBounds

@[expose] public section


/-! Actual prime counting, extracted only from the q=1 term of Standard BV.
The fixed normalization is κ₀=2/log 2. Real endpoint changes are paid by an
integrable short interval, not by replacing the logarithmic integral argument. -/
namespace AnalyticNumberTheory.LargeSieve.PanPrincipal
open Classical Finset Filter
open MathlibNt.SieveTheory.BombieriVinogradov MathlibNt.SieveTheory.LiuWeight
open scoped BigOperators Topology
noncomputable section

def primeCount (t : ℕ) : ℝ :=
  ∑ p ∈ range (t + 1), if p.Prime then (1 : ℝ) else 0

theorem primeCount_sub_li_eq_standard (t : ℕ) :
    primeCount t - liuLogarithmicIntegral (2 / Real.log 2) t =
      standardPrimeAPError t 1 0 := by
  simp [primeCount, standardPrimeAPError, primesInAP, trueLogarithmicIntegral,
    Nat.ModEq, Finset.sum_boole]
  congr 1
  apply Finset.filter_congr
  intro p _hp
  simp only [Nat.mod_one, and_true]

/-- A positive real power dominates any prescribed logarithmic power. -/
theorem eventually_log_rpow_le_rpow (b d : ℝ) (hd : 0 < d) :
    ∀ᶠ N : ℕ in atTop, Real.log (N : ℝ) ^ b ≤ (N : ℝ) ^ d := by
  exact MathlibNt.Analysis.eventually_nat_log_rpow_le_rpow b d hd

theorem eventually_one_le_panModulusCutoff (b : ℝ) :
    ∀ᶠ N : ℕ in atTop, 1 ≤ panModulusCutoff N b := by
  filter_upwards [eventually_log_rpow_le_rpow b (1 / 2) (by norm_num),
    eventually_ge_atTop (2 : ℕ)] with N h hN
  apply Nat.le_floor
  have hlog : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  simpa only [Nat.cast_one] using (one_le_div (Real.rpow_pos_of_pos hlog b)).mpr h


/-- Actual short-interval bound for Liu's Li, uniformly in its additive normalization. -/
theorem abs_li_sub_le_short (κ : ℝ) {x y : ℝ}
    (hx : 2 ≤ x) (hxy : x ≤ y) (hy : y ≤ x + 1) :
    |liuLogarithmicIntegral κ y - liuLogarithmicIntegral κ x| ≤ 1 / Real.log 2 := by
  have hid : liuLogarithmicIntegral κ y - liuLogarithmicIntegral κ x =
      ∫ t in x..y, 1 / Real.log t := by
    unfold liuLogarithmicIntegral
    rw [add_sub_add_left_eq_sub]
    exact intervalIntegral.integral_interval_sub_left
      (liuLogarithmicIntegrand_intervalIntegrable (hx.trans hxy))
      (liuLogarithmicIntegrand_intervalIntegrable hx)
  have hb : ‖∫ t in x..y, 1 / Real.log t‖ ≤ (1 / Real.log 2) * |y - x| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro t ht
    rw [Set.uIoc_of_le hxy] at ht
    have ht2 : 2 ≤ t := hx.trans ht.1.le
    rw [Real.norm_eq_abs, abs_of_nonneg (liuLogarithmicIntegrand_nonneg ht2)]
    exact one_div_le_one_div_of_le (Real.log_pos (by norm_num : (1 : ℝ) < 2))
      (Real.log_le_log (by norm_num) ht2)
  rw [hid]
  calc
    _ ≤ (1 / Real.log 2) * (y - x) := by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hxy)] using hb
    _ ≤ 1 / Real.log 2 := by
      exact (mul_le_mul_of_nonneg_left (by linarith : y - x ≤ 1)
        (by positivity)).trans_eq (mul_one _)



end
end AnalyticNumberTheory.LargeSieve.PanPrincipal