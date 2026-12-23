module
public import TableInputs
public import WindowBarrier

@[expose] public section


/-! Measure the distance needed before a supply estimate can exceed
the old count, even without a prediction about rejected candidates. -/
namespace PrimeWindows.Benchmark
open Real Filter
noncomputable section

theorem rate_floor {x y : ℕ} {q k : ℝ} (hx : 1 < x) (hy : 1 < y)
    (ratio : (x:ℝ) = q*y) (kp : 0 < k) (cap : log x ≤ k*log y) :
    q/k^2 * forecast y ≤ forecast x := by
  have lx : 0 < log (x:ℝ) := log_pos (by exact_mod_cast hx)
  have ly : 0 < log (y:ℝ) := log_pos (by exact_mod_cast hy)
  let C := 2 * ∏' p, localFactor p
  have c : 0 ≤ C := le_trans zero_le_one normalization
  change q/k^2 * (C*y/(log y)^2) ≤ C*x/(log x)^2
  apply le_trans _ (div_le_div_of_nonneg_left
    (show 0 ≤ C*x by positivity) (sq_pos_of_pos lx) (pow_le_pow_left₀ lx.le cap 2))
  apply le_of_eq
  conv => rhs; arg 1; rw [ratio]
  field_simp




#print axioms rate_floor
end
end PrimeWindows.Benchmark
