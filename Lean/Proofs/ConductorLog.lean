module
public import ConductorUniform

@[expose] public section


namespace PrimeWindows.Brun.Pole.Gu
open Real Set MeasureTheory Finset Filter Topology
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 4600

def bank (n : ℕ) : ℝ := 1/log (max 2 ((n:ℝ)-1))
def debit (n : ℕ) : ℝ := bank n - bank (n+1)

theorem bank_pos (n : ℕ) : 0 < bank n :=
  one_div_pos.mpr (log_pos (lt_of_lt_of_le (by norm_num) (le_max_left ..)))

theorem debit_nn (n : ℕ) : 0 ≤ debit n := by
  unfold debit bank
  apply sub_nonneg.mpr
  apply one_div_le_one_div_of_le
  · exact log_pos (lt_of_lt_of_le (by norm_num) (le_max_left ..))
  · apply Real.log_le_log (lt_of_lt_of_le (by norm_num) (le_max_left ..))
    apply max_le_max le_rfl
    push_cast
    linarith

theorem series_debit : Summable debit := by
  apply summable_of_sum_range_le (c:=bank 0) debit_nn
  intro n
  unfold debit
  rw [sum_range_sub']
  exact sub_le_self _ (bank_pos _).le

theorem price_log {n : ℕ} (hn : 3 ≤ (n:ℝ)) :
    1/(n:ℝ)/(log n)^2 ≤ debit n := by
  have h : 1 < (n:ℝ)-1 := by linarith
  have p : 0 < (n:ℝ) := by linarith
  have p' : 0 < (n:ℝ)-1 := by linarith
  have u := log_pos h
  have v := Real.log_le_log p' (by linarith : (n:ℝ)-1 ≤ n)
  have r := one_sub_inv_le_log_of_pos (div_pos p p')
  rw [Real.log_div p.ne' p'.ne',inv_div] at r
  have e : 1/(n:ℝ) ≤ log n - log (n-1) := by
    rwa [show 1-(n-1:ℝ)/n = 1/(n:ℝ) by field_simp; ring] at r
  unfold debit bank
  push_cast
  rw [show (n:ℝ)+1-1 = (n:ℝ) by ring, max_eq_right (by linarith : 2 ≤ (n:ℝ)-1),
    max_eq_right (by linarith : 2 ≤ (n:ℝ))]
  have g := u.trans_le v
  calc
    _ ≤ (log n-log (n-1)) / (log n)^2 := div_le_div_of_nonneg_right e (sq_nonneg _)
    _ ≤ (log n-log (n-1)) / (log (n-1)*log n) :=
      div_le_div_of_nonneg_left (sub_nonneg.mpr v) (by positivity)
        (by rw [sq]; exact mul_le_mul_of_nonneg_right v g.le)
    _ = _ := by field_simp

#print axioms price_log
end
end PrimeWindows.Brun.Pole.Gu
