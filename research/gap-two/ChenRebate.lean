import ChenGreedy

namespace GapTwo.Chen
open Strip Strip.Survivor Finset Filter Real Classical
open Strip.Triple
open ArithmeticFunction hiding log
open GapTwo.Lift GapTwo.Moments
noncomputable section

/-- The first column whose coefficient has survived m cancellations
has degree m+1, i.e. m+2 factors. Column indices here start at zero. -/
def tailCount (m X i : ℕ) := countAt X (m+1+i)

def penalty (m : ℕ) (r : ℝ) (i : ℕ) :=
  Lift.residual m (m+1+i) * r^(m+1+i) / gain m

def rebate (m : ℕ) (r : ℝ) (B : ℕ → ℕ → ℕ) (n : ℕ) :=
  payment (penalty m r) (cheapest B) n

variable {r a : ℝ} {X m n : ℕ} {B : ℕ → ℕ → ℕ}

theorem positive_penalty (p : 0 ≤ r) (m i : ℕ) : 0 ≤ penalty m r i :=
  div_nonneg (mul_nonneg (unit m (show 0 < m+1+i by omega)).1 (pow_nonneg p _))
    (zero_le_one.trans (gain_ge _))

theorem decreasing_penalty (p : 0 ≤ r) (w : r ≤ 1/2) (m : ℕ) :
    Antitone (penalty m r) := by
  apply antitone_nat_of_succ_le
  intro i
  let j := m+1+i
  have v : 0 < j := by unfold j;omega
  have h : m < j := by unfold j;omega
  apply div_le_div_of_nonneg_right _ (zero_le_one.trans (gain_ge m))
  change Lift.residual m (j+1)*r^(j+1) ≤ Lift.residual m j*r^j
  rw [pow_succ]
  have u := mul_le_mul_of_nonneg_right (step_ratio h) (mul_nonneg (pow_nonneg p j) p)
  have b := mul_le_mul_of_nonneg_left w (mul_nonneg (unit m v).1 (pow_nonneg p j))
  linarith only [u,b]

theorem histogram (X : ℕ) {S : Finset ℕ} {f : ℕ → ℝ} (p : ∀ j, 0 ≤ f j) :
    (∑ j ∈ S, f j * countAt X j) ≤ ∑ q ∈ primes X, f (degree q) := by
  have h : ∀ q ∈ primes X, degree q ∈ S ∪ bins X :=
    fun _ i => mem_union_right _ (mem_insert_of_mem (mem_image_of_mem degree i))
  have t := sum_fiberwise_of_maps_to' h f
  rw [←t]
  simp only [sum_const,nsmul_eq_mul]
  simp only [countAt, mul_comm (f _) _]
  exact sum_le_sum_of_subset_of_nonneg subset_union_left
    (fun j _ _ => mul_nonneg (Nat.cast_nonneg _) (p j))

theorem actual (m n X : ℕ) (p : 0 ≤ r) :
    payment (penalty m r) (tailCount m X) n ≤ debt m r X / gain m := by
  let f (j : ℕ) := if 0 < j then Lift.residual m j * r^j / gain m else 0
  have j (i : ℕ) : 0 ≤ f i := by
    unfold f
    split
    next g => exact div_nonneg (mul_nonneg (unit m g).1 (pow_nonneg p _)) (zero_le_one.trans (gain_ge _))
    exact le_rfl
  have g := histogram X (S:=(range n).image (m+1+·)) j
  rw [sum_image (fun _ _ _ _ e => Nat.add_left_cancel e)] at g
  refine le_trans (le_of_eq ?_) (g.trans_eq ?_)
  · apply sum_congr rfl
    intro i _
    rw [show f (m+1+i) = penalty m r i from if_pos (by omega : 0 < m+1+i)]
    rfl
  rw [debt,sum_div]
  apply sum_congr rfl
  intro q _
  unfold f degree
  split
  next t =>
    rw [if_neg (by intro e;rw [cardFactors_apply_prime e] at t;omega : ¬ (q+2).Prime)]
  next t =>
    have w : (q+2).Prime := by by_contra u; exact t (index u)
    rw [if_pos w,zero_div]

theorem deduction (v : meets B (tailCount m X) n) (p : 0 ≤ a) (u : a ≤ r) (b : r ≤ 1/2) :
    rebate m a B n ≤ debt m r X / gain m := by
  refine (minimum v (positive_penalty p m) (decreasing_penalty p (u.trans b) m)).trans
    (le_trans ?_ (actual m n X (p.trans u)))
  apply sum_le_sum
  intro i _
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ p u _) (unit m (by omega : 0<m+1+i)).1)
    (zero_le_one.trans (gain_ge _))) (Nat.cast_nonneg _)

#print axioms decreasing_penalty
#print axioms actual
#print axioms deduction
end
end GapTwo.Chen
