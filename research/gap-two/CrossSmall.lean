import CrossBound

namespace GapTwo.Cross
open Strip Strip.Survivor Finset Filter Real Classical
open GapTwo.Chen hiding charge depth
open GapTwo.Lift hiding charge depth target
open GapTwo.Moments
open GapTwo.Profile
open ArithmeticFunction hiding log
open scoped Topology
open GapTwo.Paired
noncomputable section

open GapTwo.Multi

theorem compare_wt {r : ℝ} (u : 0 ≤ r) {j : ℕ} (e : 0 < j) :
    r^j ≤ 2 * wt r j := by
  have p : (2:ℝ) ≤ (2:ℝ)^j := by
    simpa using (pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) e)
  have q : r^j / (2:ℝ)^j ≤ r^j / 2 :=
    div_le_div_of_nonneg_left (by positivity) (by norm_num) p
  rw [wt,div_pow]
  linarith only [q]

theorem deduction_small {r : ℝ} (u : 0 ≤ r) (m j : ℕ) :
    deductionAt m r j ≤ 2*wt r j := by
  rw [deductionAt]
  split
  · exact mul_nonneg (by norm_num) (Multi.bounds u _).1
  next h =>
    have p := Nat.pos_of_ne_zero h
    exact (charge_bounds u m p).2.trans (compare_wt u p)

theorem shifted_small {r : ℝ} (u : 0 ≤ r) {m : ℕ} (p : 0 < m) (j : ℕ) :
    charge m r (j+1) ≤ r*(2*wt r j) := by
  rcases Nat.eq_zero_or_pos j with j|e
  · subst j
    rw [charge,zero_after (by omega) (by omega),zero_mul,zero_div]
    exact mul_nonneg u (mul_nonneg (by norm_num) (Multi.bounds u _).1)
  exact (charge_bounds u m (Nat.succ_pos j)).2.trans ((pow_succ' r j).le.trans
    (mul_le_mul_of_nonneg_left (compare_wt u e) u))

theorem both_small (X d : ℕ) (tag : ℕ → ℕ) {a : ℝ} (p : 0 < a) (l : 0 < Drift.scale X) :
    omitted X tag (2*d+1) (a/Drift.scale X) ≤ 2*observed X tag a ∧
    dropAt (sample X tag) (2*d+1) (a/Drift.scale X) ≤ 2*observed X tag a := by
  have t : 0 < a / Drift.scale X := by positivity
  rw [all_columns,by_labels,Finset.mul_sum]
  constructor
  · exact sum_le_sum fun i _ => deduction_small t.le _ _
  apply le_of_mul_le_mul_left _ t
  rw [residual_drop,Finset.mul_sum]
  exact sum_le_sum fun i _ => shifted_small t.le (by omega) _

#print axioms compare_wt
#print axioms deduction_small
#print axioms shifted_small
#print axioms both_small
end
end GapTwo.Cross
