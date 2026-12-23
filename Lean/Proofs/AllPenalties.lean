module
public import MarkedFixed
public import TwoMoments

@[expose] public section


/-! Turn fixed-count bounds into a bound on every miss simultaneously.
Choose the truncation from the requested error, then use the uniform
moment theorem at twice the argument for the entire remaining tail. -/
namespace GapTwo.Moments
open Strip Finset Filter Real Classical
open ArithmeticFunction hiding log
open scoped Topology
noncomputable section

def penalty (r : ℝ) (X : ℕ) := Soft.mass r X - ((Soft.twins X).card:ℝ)
def term (r : ℝ) (X i : ℕ) := ((Thin.exactCount X (i+1)).card:ℝ) * r^i

theorem split {r : ℝ} (v : 0 ≤ r) (X n : ℕ) :
    penalty r X ≤ (∑ i ∈ range n, term r X (i+1)) + (1/2:ℝ)^n * Soft.mass (2*r) X := by
  simp only [penalty,Soft.mass,Tail.total,Soft.twins,term,Thin.exactCount,
    ←sum_boole,sum_mul,Finset.mul_sum,←sum_sub_distrib]
  rw [sum_comm,←sum_add_distrib]
  apply sum_le_sum
  intro p _
  have t := cardFactors_pos_iff_one_lt.mpr (show 1 < p+2 by omega)
  simp only [←cardFactors_eq_one_iff_prime]
  generalize cardFactors (p+2) = k at t ⊢
  have u := fun i (_ : i ∈ range n) =>
    (show 0 ≤ (if k = i+1+1 then (1:ℝ) else 0) * r^(i+1) from
      mul_nonneg (by split <;> norm_num) (pow_nonneg v _))
  have a : 0 ≤ (1/2:ℝ)^n * (2*r)^(k-1) := by positivity
  by_cases b : k = 1
  · subst k
    rw [if_pos rfl]
    norm_num only [Nat.sub_self,pow_zero,sub_self]
    exact add_nonneg (sum_nonneg u) a
  rw [if_neg b,sub_zero]
  rcases lt_or_ge (k-2) n with h|h
  · refine le_add_of_le_of_nonneg ?_ a
    refine le_trans ?_ (single_le_sum u (mem_range.mpr h))
    rw [if_pos (by omega),one_mul,show k-2+1 = k-1 by omega]
  refine le_add_of_nonneg_of_le (sum_nonneg u) ?_
  have z := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
    (show n ≤ k-1 by omega)
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right z (pow_nonneg (by positivity : 0 ≤ 2*r) _))
  rw [←mul_pow,show 1/2*(2*r)=r by ring]


#print axioms split
end
end GapTwo.Moments
