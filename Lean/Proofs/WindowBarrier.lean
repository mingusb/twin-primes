module
public import ForecastScale

@[expose] public section


/-! An obstruction to a positive result from cumulative rates at the two
ends of a short band. Direct local counts or a sharper earlier ceiling
are independent inputs and are unaffected. -/
namespace PrimeWindows.Benchmark
open Real
noncomputable section

theorem rate_drops {x y : ℕ} (hy : 1 < y) (xy : y ≤ x) :
    (y:ℝ)*forecast x ≤ (x:ℝ)*forecast y := by
  have ly : 0 < log y := log_pos (by exact_mod_cast hy)
  have l : log (y:ℝ) ≤ log (x:ℝ) := log_le_log (by exact_mod_cast show 0 < y by omega) (by exact_mod_cast xy)
  let K := 2 * ∏' p, localFactor p
  have k : 0 ≤ K := le_trans zero_le_one normalization
  change (y:ℝ)*(K*x/(log x)^2) ≤ (x:ℝ)*(K*y/(log y)^2)
  rw [← mul_div_assoc,← mul_div_assoc,show (y:ℝ)*(K*x)=(x:ℝ)*(K*y) by ring]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (pow_le_pow_left₀ ly.le l 2)

theorem ratio_needed {x y : ℕ} {a c : ℝ}
    (hy : 1 < y) (xy : y ≤ x) (hc : 0 ≤ c)
    (rise : a*forecast y < c*forecast x) :
    a*(y:ℝ) < c*(x:ℝ) := by
  apply lt_of_mul_lt_mul_right _ (forecast_ge y)
  have yp : 0 < (y:ℝ) := by exact_mod_cast show 0 < y by omega
  linarith only [mul_lt_mul_of_pos_left rise yp,mul_le_mul_of_nonneg_left (rate_drops hy xy) hc]





#print axioms rate_drops
end
end PrimeWindows.Benchmark
