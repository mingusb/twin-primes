import ForecastScale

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

theorem no_doubling {y : ℕ} {a b c ε l r : ℝ}
    (hy : 1 < y) (e : 0 ≤ ε) (hl : 0 ≤ l) (hr : 0 ≤ r)
    (hb : 0 ≤ b) (hc : 0 ≤ c) (ba : 2*b ≤ a) (ca : 2*c ≤ a) :
    credit a b c ε y l r = 0 := by
  have low (d : ℝ) (hd : 0 ≤ d) (small : 2*d ≤ a) :
      d*forecast (2*y) ≤ (a+ε)*forecast y := by
    by_contra! rise
    have f := ratio_needed hy (show y ≤ 2*y by omega) hd rise
    push_cast at f
    linarith only [f,mul_le_mul_of_nonneg_right
      (show 2*d ≤ a+ε by linarith only [small,e]) (Nat.cast_nonneg (α:=ℝ) y)]
  exact max_eq_left (sub_nonpos.mpr (max_le
    ((sub_le_self _ hl).trans (low _ hb ba)) ((sub_le_self _ hr).trans (low _ hc ca))))

theorem table_zero {y : ℕ} {ε l r : ℝ} (hy : 1 < y) (e : 0 ≤ ε)
    (hl : 0 ≤ l) (hr : 0 ≤ r) :
    credit 3.18703 1.2806 0.345435 ε y l r = 0 ∧
    credit 3.186442 1.28272 0.348894 ε y l r = 0 := by
  constructor <;> exact no_doubling hy e hl hr (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

theorem required_length {x y : ℕ} {a c ε R : ℝ}
    (hy : 1 < y) (xy : y ≤ x) (hc : 0 ≤ c) (e : 0 ≤ ε) (cost : 0 ≤ R)
    (wins : R + (a+ε)*forecast y < c*forecast x) :
    a*(y:ℝ) < c*(x:ℝ) :=
  ratio_needed hy xy hc
    (by linarith only [wins,cost,mul_nonneg e (forecast_ge y)])

theorem table_lengths {x y : ℕ} {ε R : ℝ}
    (hy : 1 < y) (xy : y ≤ x) (e : 0 ≤ ε) (cost : 0 ≤ R) :
    (R + (3.18703+ε)*forecast y < 0.345435*forecast x → 3187030*y < 345435*x) ∧
    (R + (3.186442+ε)*forecast y < 0.348894*forecast x → 3186442*y < 348894*x) := by
  constructor
  · intro wins
    have h := required_length hy xy (by norm_num : (0:ℝ) ≤ 0.345435) e cost wins
    exact_mod_cast (show (3187030:ℝ)*y < 345435*x by linarith only [h])
  · intro wins
    have h := required_length hy xy (by norm_num : (0:ℝ) ≤ 0.348894) e cost wins
    exact_mod_cast (show (3186442:ℝ)*y < 348894*x by linarith only [h])

#print axioms rate_drops
#print axioms table_zero
#print axioms table_lengths
end
end PrimeWindows.Benchmark
