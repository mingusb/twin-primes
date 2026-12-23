import TableInputs
import WindowBarrier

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

theorem sixteen {y : ℕ} (hy : 2^64 ≤ y) :
    4096/289 * forecast y ≤ forecast (16*y) := by
  have p : 1 < y := lt_of_lt_of_le (by decide) hy
  have s : (0:ℝ) < y := by exact_mod_cast (show 0 < y by omega)
  have t := Real.log_le_log (by positivity : (0:ℝ) < 2^64)
    (show (2:ℝ)^64 ≤ y by exact_mod_cast hy)
  rw [Real.log_pow] at t
  have l : Real.log ((16*y:ℕ):ℝ) ≤ 17/16 * Real.log y := by
    rw [Nat.cast_mul,Real.log_mul (by norm_num) s.ne',
      show ((16:ℕ):ℝ) = (2:ℝ)^4 by norm_num, Real.log_pow]
    norm_num at t ⊢
    linarith only [t]
  rw [show (4096:ℝ)/289 = 16/(17/16)^2 by norm_num]
  exact rate_floor (by omega) p (by norm_num) (by norm_num) l

theorem wide_allowance {y : ℕ} (big : 2^64 ≤ y) :
    1.7088*forecast y < allowance 3.18703 0.345435 0.00001 (16*y) y ∧
    1.7584*forecast y < allowance 3.186442 0.348894 0.00001 (16*y) y := by
  have p := forecast_gt (show 1 < y from lt_of_lt_of_le (by decide) big)
  unfold allowance
  constructor <;> linarith only [sixteen big,p]

/-- For a fixed starting cutoff y, choose the least power of two
which leaves a positive allowance in the stated comparison. -/
theorem first_scale {y : ℕ} (big : 2^64 ≤ y) (m : ℕ) (short : m < 4) :
    allowance 3.18703 0.345435 0.00001 (2^m*y) y ≤ 0 ∧
    allowance 3.186442 0.348894 0.00001 (2^m*y) y ≤ 0 := by
  have p : 1 < y := lt_of_lt_of_le (by decide) big
  have base : y ≤ 2^m*y := Nat.le_mul_of_pos_left _ (by positivity)
  have hi : 2^m*y ≤ 8*y := Nat.mul_le_mul_right y
    (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : m ≤ 3))
  have q := table_lengths p base (by norm_num : (0:ℝ) ≤ 0.00001) (le_refl 0)
  simp only [zero_add] at q
  unfold allowance
  constructor
  · exact sub_nonpos.mpr (le_of_not_gt fun h => by have := q.1 h; omega)
  · exact sub_nonpos.mpr (le_of_not_gt fun h => by have := q.2 h; omega)

#print axioms rate_floor
#print axioms wide_allowance
#print axioms first_scale
end
end PrimeWindows.Benchmark
