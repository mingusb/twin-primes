module
public import StepLower

@[expose] public section


namespace Calculator.SieveWindow
open Real Set MeasureTheory
noncomputable section


def arg (x : ℚ) := (x-1)/(x+1)
def l (x : ℚ) := let z := arg x; 2*(z+z^3/3+z^5/5+z^7/7)
def u (x : ℚ) := let z := arg x; l x + 2*z^9/(1-z^2)
theorem bounds (x : ℚ) (hx : 1 ≤ x) : (l x : ℝ) ≤ log x ∧ log x ≤ (u x : ℝ) := by
  have px : (1:ℝ) ≤ x := by exact_mod_cast hx
  have h : (arg x : ℝ) = ((x:ℝ)-1)/(x+1) := by unfold arg; push_cast; rfl
  have hz : 0 ≤ (arg x : ℝ) := by rw [h]; exact div_nonneg (by linarith) (by linarith)
  have h1 : (arg x : ℝ) < 1 := by
    rw [h,div_lt_iff₀ (by linarith : (0:ℝ) < x+1)]; linarith
  have he : (1+(arg x : ℝ))/(1-arg x) = x := by
    rw [div_eq_iff (by linarith : (1:ℝ)-arg x ≠ 0),h]
    have hp : (0:ℝ) < x+1 := by linarith
    field_simp
    ring
  have ll := sum_range_le_log_div hz h1 4
  have uu := log_div_le_sum_range_add hz h1 4
  rw [he] at ll uu
  norm_num [Finset.sum_range_succ] at ll uu
  unfold u l
  dsimp
  push_cast
  rw [mul_div_assoc]
  constructor <;> linarith
