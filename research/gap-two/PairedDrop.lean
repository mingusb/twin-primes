import PairedPrice

namespace GapTwo.Paired
open Strip Strip.Survivor Finset Filter Real Classical
open GapTwo.Chen hiding charge depth
open GapTwo.Lift hiding charge depth target
open GapTwo.Moments
open GapTwo.Profile
open ArithmeticFunction hiding log
open scoped Topology
noncomputable section

theorem split_drop {m : ℕ} {r : ℝ} (p : 0 ≤ r) (j : ℕ) :
    charge m r (j+1) ≤ (if j=m then charge m r (m+1) else 0) + 2*r*deductionAt m r j := by
  rcases lt_trichotomy j m with u|u|u
  · rw [charge,zero_after (Nat.succ_pos j) u,zero_mul,zero_div,if_neg u.ne,zero_add]
    apply mul_nonneg (by positivity)
    rw [deductionAt]
    split
    · exact le_rfl
    next a => exact (charge_bounds p m (Nat.pos_of_ne_zero a)).1
  · subst j
    rw [if_pos rfl]
    apply le_add_of_nonneg_right
    apply mul_nonneg (by positivity)
    rw [deductionAt]
    split
    · exact le_rfl
    next a => exact (charge_bounds p m (Nat.pos_of_ne_zero a)).1
  rw [if_neg u.ne',zero_add,deductionAt,if_neg (by omega : j ≠ 0)]
  have q := discount p m (j-(m+1))
  unfold Chen.penalty at q
  rw [←Nat.add_assoc,show m+1+(j-(m+1))=j by omega] at q
  exact q

theorem drop_bill (d X : ℕ) (tag : ℕ → ℕ) {r : ℝ} (p : 0 ≤ r) :
    r * dropAt (sample X tag) (2*d+1) r ≤
    (bin X tag (2*d+1):ℝ)*charge (2*d+1) r (2*d+1+1) + 2*r*omitted X tag (2*d+1) r := by
  let m := 2*d+1
  have h := deduction d X tag r
  rw [adjust _ (by omega),←all_columns] at h
  unfold omitted at h
  have v : r * dropAt (sample X tag) m r = ∑ q ∈ primes X, charge m r (tag q+1) := by
    unfold m
    linarith only [h]
  rw [v,all_columns,Finset.mul_sum]
  have w : (bin X tag m:ℝ) * charge m r (m+1) =
      ∑ q ∈ primes X, if tag q=m then charge m r (m+1) else 0 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    rfl
  rw [w,←sum_add_distrib]
  exact sum_le_sum (fun q _ => split_drop p (tag q))

#print axioms split_drop
#print axioms drop_bill
end
end GapTwo.Paired
