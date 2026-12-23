import ChenExample

namespace GapTwo.Chen
open Strip Strip.Survivor Finset Filter Real Classical
open Strip.Triple
open ArithmeticFunction hiding log
open GapTwo.Lift GapTwo.Moments
noncomputable section

theorem discount {r : ℝ} (p : 0 ≤ r) (m i : ℕ) :
    penalty m r (i+1) ≤ 2*r*penalty m r i := by
  let j := m+1+i
  have v : m < j := by unfold j; omega
  unfold penalty
  rw [←Nat.add_assoc,pow_succ,←mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (zero_le_one.trans (gain_ge m))
  have u := mul_le_mul_of_nonneg_right (step_ratio v) (mul_nonneg (pow_nonneg p j) p)
  change Lift.residual m (j+1) * (r^j*r) ≤ 2*r*(Lift.residual m j*r^j)
  exact u.trans_eq (by ring)

/-- An interior column appears twice. The earlier pair uses its own
cost, the later one at most 2r times its cost. -/
theorem overlap {r : ℝ} (p : 0 ≤ r) (m n : ℕ) (N : ℕ → ℕ) :
    (∑ i ∈ range n, penalty m r (i+1) * ((N i : ℝ)+N (i+1))) ≤
    (1+2*r)*payment (penalty m r) N (n+1) := by
  have h (i : ℕ) := mul_nonneg (positive_penalty p m i) (Nat.cast_nonneg (α:=ℝ) (N i))
  have a : (∑ i ∈ range n, penalty m r (i+1) * N i) ≤
      2*r*payment (penalty m r) N (n+1) := by
    have b : payment (penalty m r) N n ≤ payment (penalty m r) N (n+1) := by
      unfold payment
      rw [sum_range_succ]
      exact le_add_of_nonneg_right (h n)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left b (by positivity : (0:ℝ) ≤ 2*r))
    rw [payment,Finset.mul_sum]
    apply sum_le_sum
    intro i _
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right (discount p m i) (Nat.cast_nonneg _)
  have b : (∑ i ∈ range n, penalty m r (i+1) * N (i+1)) ≤
      payment (penalty m r) N (n+1) := by
    rw [payment,sum_range_succ']
    exact le_add_of_nonneg_right (h 0)
  simp only [mul_add,sum_add_distrib]
  linarith only [a,b]

theorem all_overlaps {r : ℝ} (p : 0 ≤ r) (m n X : ℕ) :
    (∑ i ∈ range n, penalty m r (i+1) * ((tailCount m X i:ℝ)+tailCount m X (i+1))) ≤
    (1+2*r)*(debt m r X / gain m) :=
  (overlap p m n _).trans (mul_le_mul_of_nonneg_left (actual m (n+1) X p) (by positivity))

#print axioms discount
#print axioms overlap
#print axioms all_overlaps
end
end GapTwo.Chen
