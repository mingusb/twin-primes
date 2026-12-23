import PairedFrontier

namespace GapTwo.Paired
open Strip Strip.Survivor Finset Filter Real Classical
open GapTwo.Chen hiding charge depth
open GapTwo.Lift hiding charge depth target
open GapTwo.Moments
open GapTwo.Profile
open ArithmeticFunction hiding log
open scoped Topology
noncomputable section

theorem drop_relation (m : ℕ) (F : ℝ → ℝ) (t : ℝ) :
    2^(m+1)*dropAt F (m+1) t = extrapolate F m t - extrapolate F (m+1) t := by
  have g : 0 < (2:ℝ)^(m+1)-1 := (by positivity : 0 < (2:ℝ)^m).trans_le (Lift.step m)
  rw [dropAt,Nat.add_sub_cancel,extrapolate]
  field_simp
  ring

theorem positive_drop (d : ℕ) {a : ℝ} (p : 0 < a) :
    ∀ᶠ X : ℕ in atTop, 0 < dropAt (fun t => Soft.mass t X) (2*d+1) (a/Drift.scale X) := by
  have h := (account_nonneg (2*d+1) 0 p.le).trans_lt (below_full p (2*d+1) 0)
  filter_upwards [Chen.bound p.le d (mul_pos (by norm_num : (0:ℝ) < 0.34325) h),
    Drift.scale_limit.eventually (eventually_gt_atTop 0)] with X b l
  rw [zero_mul,add_zero] at b
  have q := Lift.even d X (a/Drift.scale X)
  have w := div_nonneg (Lift.debt_nonnegative (by positivity : 0 ≤ a/Drift.scale X) (2*d) X)
    (zero_le_one.trans (gain_ge (2*d)))
  rw [←q] at w
  apply pos_of_mul_pos_right _ (by positivity : 0 ≤ (2:ℝ)^(2*d+1))
  rw [drop_relation]
  exact sub_pos.mpr (b.trans_le (sub_nonneg.mp w))

theorem strict_band (d n : ℕ) {a : ℝ} (p : 0 < a) (v : ℝ)
    (h : 4*a ≤ (((2*d+1:ℕ):ℝ)+1+n+1)) :
    0.34325 * account (2*d+1) a n + bonus (2*d+1) a v < threshold (2*d+1) a v ∧
    threshold (2*d+1) a v ≤
      0.34325 * (account (2*d+1) a n + 2 * fee (2*d+1) a n) + bonus (2*d+1) a v := by
  exact ⟨add_lt_add_left (mul_lt_mul_of_pos_left (below_full p _ _) (by norm_num)) _,
    add_le_add_left (mul_le_mul_of_nonneg_left (upper_full p _ _ h) (by norm_num)) _⟩

#print axioms drop_relation
#print axioms positive_drop
#print axioms strict_band
end
end GapTwo.Paired
