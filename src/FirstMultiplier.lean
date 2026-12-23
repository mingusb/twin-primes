import WideRange
import FiveCredit

/-! Compare the first whole-number multipliers at which the rates
leave a positive residual allowance. This is a necessary test, never
a claim that the actual number of rejections fits the allowance. -/
namespace PrimeWindows.Benchmark
open Real Filter
noncomputable section

def balanceAt (a c : ℝ) (y m : ℕ) := allowance a c 0.00001 (m*y) y

theorem short_scale {y m : ℕ} {a c : ℝ} (big : 1 < y) (pos : 1 ≤ m)
    (hc : 0 ≤ c) (h : c*m ≤ a+0.00001) : balanceAt a c y m ≤ 0 := by
  have hi : y ≤ m*y := by simpa using Nat.mul_le_mul_right y pos
  unfold balanceAt allowance
  apply sub_nonpos.mpr
  by_contra! meet
  have g := ratio_needed big hi hc meet
  rw [Nat.cast_mul,← mul_assoc] at g
  exact g.not_ge (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _))

set_option exponentiation.threshold 8192

theorem rate16 {y m : ℕ} (big : 2^4096 ≤ y) (p : 1 ≤ m) (q : m ≤ 16) :
    (m:ℝ)/(1025/1024)^2 * forecast y ≤ forecast (m*y) := by
  have pos := lt_of_lt_of_le (by decide +kernel : 1 < (2:ℕ)^4096) big
  have yp : 0 < (y:ℝ) := by exact_mod_cast show 0 < y by omega
  have h : y ≤ m*y := by simpa using Nat.mul_le_mul_right y p
  have ylog := log_le_log (by positivity : (0:ℝ) < 2^4096)
    (show (2:ℝ)^4096 ≤ y by exact_mod_cast big)
  have xlog := log_le_log (by exact_mod_cast show 0 < m*y by omega : 0 < ((m*y:ℕ):ℝ))
    (show ((m*y:ℕ):ℝ) ≤ (16:ℝ)*y by exact_mod_cast Nat.mul_le_mul_right y q)
  rw [log_pow] at ylog
  rw [log_mul (by norm_num) yp.ne',show (16:ℝ) = 2^4 by norm_num,log_pow] at xlog
  apply rate_floor (pos.trans_le h) pos (Nat.cast_mul m y) (by norm_num)
  push_cast at xlog ylog ⊢
  linarith only [xlog,ylog]

theorem before_and_after {y : ℕ} (big : 2^4096 ≤ y) :
    (∀ m, 1 ≤ m → m < 10 → balanceAt 3.18703 0.345435 y m ≤ 0) ∧
    0.25*forecast y < balanceAt 3.18703 0.345435 y 10 ∧
    (∀ m, 1 ≤ m → m < 9 → balanceAt 3.176883 0.353953 y m ≤ 0) ∧
    0.00247*forecast y < balanceAt 3.176883 0.353953 y 9 := by
  have b := lt_of_lt_of_le (by decide +kernel : 1 < (2:ℕ)^4096) big
  have c := forecast_gt b
  have h := rate16 big (by decide : 1 ≤ 9) (by decide)
  have g := rate16 big (by decide : 1 ≤ 10) (by decide)
  norm_num at h g
  refine ⟨?_,?_,?_,?_⟩
  · intro m p q
    apply short_scale b p (by norm_num)
    have u : (m:ℝ) ≤ 9 := by exact_mod_cast show m ≤ 9 by omega
    linarith only [u]
  · unfold balanceAt allowance
    linarith only [g,c]
  · intro m p q
    apply short_scale b p (by norm_num)
    have u : (m:ℝ) ≤ 8 := by exact_mod_cast show m ≤ 8 by omega
    linarith only [u]
  · unfold balanceAt allowance
    linarith only [h,c]

/-- Both changes enter with a beneficial sign, with no duplicate terms. -/
theorem update_room (x y j : ℕ) (ε : ℝ) :
    (allowance 3.176883 0.353953 ε x y - 5*(2^j:ℝ)^13/(4*j)) -
    (allowance 3.18703 0.345435 ε x y - 26*(2^j:ℝ)^13/(4*j)) =
      0.008518*forecast x + 0.010147*forecast y + 21*(2^j:ℝ)^13/(4*j) := by
  unfold allowance
  ring

#print axioms short_scale
#print axioms rate16
#print axioms before_and_after
#print axioms update_room
end
end PrimeWindows.Benchmark
