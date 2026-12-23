import ChenRule

namespace GapTwo.Chen
open Strip Strip.Survivor Finset Filter Real Classical
open Strip.Triple
open ArithmeticFunction hiding log
open GapTwo.Lift GapTwo.Moments
noncomputable section

theorem fee_step {t : ℝ} (p : 0 < t) (m i : ℕ) :
    ((m+1+i+1:ℕ):ℝ) * fee m t (i+1) ≤ 2*t*fee m t i := by
  have w : 0 < ((m+1+i+1:ℕ):ℝ) := by positivity
  rw [fee,fee,← Nat.add_assoc m.succ i 1,Nat.factorial_succ,Nat.cast_mul]
  rw [← div_div,←mul_div_assoc,mul_div_cancel₀ _ w.ne',←mul_div_assoc]
  exact div_le_div_of_nonneg_right (discount p.le m (i+1)) (Nat.cast_nonneg _)

/-- If 4t is no greater than the first denominator, the
uncomputed part is at most twice its first term. -/
theorem upper_full {t : ℝ} (p : 0 < t) (m n : ℕ) (v : 4*t ≤ (m:ℝ)+1+n+1) :
    full m t ≤ account m t n + 2*fee m t n := by
  have step (i : ℕ) (s : n ≤ i) : 2 * fee m t (i+1) ≤ fee m t i := by
    have w : 4*t ≤ ((m+1+i+1:ℕ):ℝ) := by
      push_cast
      exact v.trans (by gcongr)
    have g := (mul_le_mul_of_nonneg_right w (fee_pos p m (i+1)).le).trans (fee_step p m i)
    apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < 2*t)
    linarith only [g]
  have g : AntitoneOn (fun i => account m t i + 2*fee m t i) (Set.Ici n) := by
    intro i u j _ h
    induction j,h using Nat.le_induction with
    | base => exact le_rfl
    | succ j w ih =>
      have a := step j (le_trans u w)
      apply le_trans _ (ih (Set.mem_Ici.mpr (le_trans u w)))
      simp only [account,sum_range_succ]
      linarith only [a]
  apply le_of_tendsto (summation m t).tendsto_sum_nat
  filter_upwards [eventually_ge_atTop n] with i u
  exact (le_add_of_nonneg_right (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (fee_pos p m i).le)).trans
    (g (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr u) u)

theorem first_band :
    0.019684675944 < 0.34325 * full 1 (1/2) ∧
    0.34325 * full 1 (1/2) < 0.019684675945 := by
  refine ⟨threshold,lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (upper_full (show (0:ℝ)<1/2 by norm_num) 1 10 (by norm_num)) (by norm_num : (0:ℝ) ≤ 0.34325)) ?_⟩
  norm_num [account,fee,penalty,sum_range_succ,Lift.residual,gain,Nat.factorial]

#print axioms fee_step
#print axioms upper_full
#print axioms first_band
end
end GapTwo.Chen
