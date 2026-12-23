module
public import RampCover

@[expose] public section


/-! Identify the exact infinite series used in the analytic hypothesis separately from its finite complement. -/
namespace PrimeWindows.Brun
open Finset

open checks Real
noncomputable section

theorem log_high {n : ℕ} (size : Y-1 ≤ n) : 43.749 ≤ log n := by
  have pos : 0 < (↑(Y-1:ℕ):ℝ) := by norm_num [Y]
  apply le_trans _ (log_le_log pos (Nat.cast_le.mpr size))
  have h : 0 < (Y:ℝ) := by norm_num [Y]
  have div := log_le_sub_one_of_pos (div_pos h pos)
  rw [log_div h.ne' pos.ne'] at div
  have a := floor_log
  norm_num [Y] at a div ⊢
  linarith only [a,div]

theorem paid_full {x : ℕ} (l : Y ≤ x) : paidTerm x = term x := by
  have h : 1 ≤ x := (show 1 ≤ Y by decide).trans l
  unfold paidTerm term
  split
  · rw [paidPair,paidAt,paidAt,full (log_high (n:=x-1) (by omega)),
      full (log_high (n:=x+1) (by omega)),weight,Nat.cast_sub h,Nat.cast_add,Nat.cast_one]
  · rfl

theorem has_remainder : HasSum (fun x => term x - paidTerm x) finiteRemainder := by
  unfold finiteRemainder partialSum paidSum
  rw [←sum_sub_distrib]
  apply hasSum_sum_of_ne_finset_zero
  intro x h
  rw [paid_full (le_of_not_gt fun a => h (mem_range.mpr a)),sub_self]

theorem smooth_sum : HasSum paidTerm smoothPart := by
  have c : HasSum term brun := converges.hasSum
  simpa only [sub_sub_cancel,smoothPart] using c.sub has_remainder



#print axioms smooth_sum
end

end PrimeWindows.Brun
