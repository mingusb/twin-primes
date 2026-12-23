import ChenOverlap

namespace GapTwo.Chen
open Strip Strip.Survivor Finset Filter Real Classical
open Strip.Triple
open ArithmeticFunction hiding log
open GapTwo.Lift GapTwo.Moments
noncomputable section

def fee (m : ℕ) (t : ℝ) (i : ℕ) : ℝ :=
  penalty m t (i+1) / (m+1+i).factorial

def account (m : ℕ) (t : ℝ) (n : ℕ) : ℝ := ∑ i ∈ range n, fee m t i

theorem convert_fee {c t : ℝ} {X : ℕ} (l : 0 < Drift.scale X) (m i : ℕ) :
    c * fee m t i * resolution X =
    penalty m (t/Drift.scale X) (i+1) *
      (c * Drift.scale X ^ (m+1+i) * forecast X / (m+1+i).factorial) := by
  rw [fee, resolution, penalty, penalty, ← Nat.add_assoc, div_pow, pow_succ (Drift.scale X)]
  have g : 0 < gain m := zero_lt_one.trans_le (gain_ge _)
  have h : (0:ℝ) < (m+1+i).factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
  field_simp

theorem one_fee {c t : ℝ} (g : c < 0.34325) (a : 0 ≤ t) (m i : ℕ) :
    ∀ᶠ X : ℕ in atTop, c * fee m t i * resolution X ≤
      penalty m (t/Drift.scale X) (i+1) * ((tailCount m X i:ℝ)+tailCount m X (i+1)) := by
  filter_upwards [asymptotic (k:=m+1+i) (by omega) g,
    Drift.scale_limit.eventually (eventually_gt_atTop 0)] with X p l
  rw [convert_fee l,tailCount,tailCount,←Nat.add_assoc]
  apply mul_le_mul_of_nonneg_left _ (positive_penalty (by positivity) m _)
  rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos _)),mul_comm _ ((m+1+i).factorial:ℝ)]
  rwa [two_bins,Nat.cast_add] at p

theorem finite_chain {c t : ℝ} (g : c < 0.34325) (a : 0 ≤ t) (m n : ℕ) :
    ∀ᶠ X : ℕ in atTop, c * account m t n * resolution X ≤
      (1+2*(t/Drift.scale X))*(debt m (t/Drift.scale X) X / gain m) := by
  have q := (eventually_all_finset (range n)).mpr (fun i _ => one_fee g a m i)
  filter_upwards [q,Drift.scale_limit.eventually (eventually_gt_atTop 0)] with X p l
  rw [account,Finset.mul_sum,Finset.sum_mul]
  exact (sum_le_sum p).trans (all_overlaps (by positivity) m n X)

#print axioms one_fee
#print axioms finite_chain
end
end GapTwo.Chen
