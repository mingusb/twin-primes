import PairedIdentity

namespace GapTwo.Paired
open Strip Strip.Survivor Finset Filter Real Classical
open GapTwo.Chen hiding charge
open GapTwo.Lift hiding charge
open GapTwo.Moments
open GapTwo.Profile
open ArithmeticFunction hiding log
open scoped Topology
noncomputable section

theorem expand (m X : ℕ) (tag : ℕ → ℕ) (t : ℝ) :
    joined (sample X tag) (m+1) t = (-1:ℝ)^(m+1) * (∑ p ∈ primes X,
      (charge (m+1) t (tag p) + charge (m+1) t (tag p+1))) := by
  rw [identity,charges,charges]
  simp only [Finset.mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro p _
  rw [shift_weight,pow_succ (-1:ℝ)]
  ring

theorem deduction (d X : ℕ) (tag : ℕ → ℕ) (t : ℝ) :
    (bin X tag 0 : ℝ) - joined (sample X tag) (2*d+1) t =
    (∑ p ∈ primes X, deductionAt (2*d+1) t (tag p)) +
    ∑ p ∈ primes X, charge (2*d+1) t (tag p+1) := by
  rw [expand,pow_succ (-1:ℝ),pow_mul,sum_add_distrib,←all_columns,omitted,sub_eq_add_neg
    (bin X tag 0:ℝ) (extrapolate _ _ _),shortfall]
  norm_num
  ring

theorem restrict {W : Finset ℕ} (X : ℕ) (tag : ℕ → ℕ) {g : ℕ → ℝ} (u : ∀ j, 0 ≤ g j) :
    ∑ k ∈ W, g k * bin X tag k ≤ ∑ p ∈ primes X, g (tag p) := by
  have a : ∀ q ∈ primes X, tag q ∈ W ∪ (primes X).image tag :=
    fun q v => mem_union_right _ (mem_image_of_mem tag v)
  rw [←sum_fiberwise_of_maps_to' a g]
  simp only [sum_const,nsmul_eq_mul,bin,mul_comm (g _) _]
  exact sum_le_sum_of_subset_of_nonneg subset_union_left
    (fun i _ _ => mul_nonneg (Nat.cast_nonneg _) (u i))

theorem paired_price (d n X : ℕ) (tag : ℕ → ℕ) {r : ℝ} (q : 0 ≤ r) :
    (∑ i ∈ range n, charge (2*d+1) r (2*d+1+i+1) *
       ((bin X tag (2*d+1+i):ℝ) + bin X tag (2*d+1+i+1))) ≤
       (bin X tag 0:ℝ) - joined (sample X tag) (2*d+1) r := by
  let m := 2*d+1
  have u (j : ℕ) : 0 ≤ deductionAt m r j := by
    rw [deductionAt];split
    next => exact le_rfl
    next h => exact (charge_bounds q m (by omega : 0 < j)).1
  have a := restrict (W:=(range n).image (fun i => m+i+1)) X tag u
  have b := restrict (W:=(range n).image (m+·)) X tag (g:=fun j => charge m r (j+1))
    (fun j => (charge_bounds q m (Nat.succ_pos j)).1)
  rw [sum_image (fun _ _ _ _ e => Nat.add_left_cancel (Nat.add_right_cancel e))] at a
  rw [sum_image (fun _ _ _ _ e => Nat.add_left_cancel e)] at b
  simp only [deductionAt,Nat.succ_ne_zero,if_false] at a
  rw [Paired.deduction,add_comm (∑ p ∈ primes X, deductionAt (2*d+1) r (tag p))]
  simp only [mul_add,sum_add_distrib]
  exact add_le_add b a

#print axioms expand
#print axioms deduction
#print axioms restrict
#print axioms paired_price
end
end GapTwo.Paired
