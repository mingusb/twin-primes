module
public import Margin

@[expose] public section


namespace GapTwo.Moments
open Strip Filter Finset Real Classical
open ArithmeticFunction hiding log
open scoped Topology
noncomputable section

def kernel (c : ℝ) (j : ℕ) := c^(j+1)-2*(c/2)^(j+1)
def weight (c : ℝ) (j : ℕ) := kernel c j / (j+1).factorial

theorem kernel_ge {c : ℝ} (v : 0 ≤ c) (j : ℕ) : 0 ≤ kernel c j := by
  have g := nonnegative v (j+2) (by omega)
  rwa [deduction,if_neg (by omega : j+2 ≠ 1),add_zero,show j+2-1=j+1 by omega] at g

theorem series (c : ℝ) : HasSum (weight c) ((exp (c/2) - 1)^2) := by
  have subseries (x : ℝ) : HasSum (fun j : ℕ => x^(j+1) / (j+1).factorial) (exp x - 1) := by
    have h : HasSum (fun j : ℕ => x^j / j.factorial) (exp x) := by
      rw [Real.exp_eq_exp_ℝ]
      exact NormedSpace.expSeries_div_hasSum_exp x
    simpa using (hasSum_nat_add_iff' 1).mpr h
  have u := (subseries c).sub ((subseries (c/2)).mul_left 2)
  have g : exp c = exp (c/2)^2 := by rw [sq,←Real.exp_add,add_halves]
  have e : exp c - 1 - 2*(exp (c/2) - 1) = (exp (c/2) - 1)^2 := by rw [g];ring
  rw [e] at u
  unfold weight
  simpa only [kernel,sub_div,mul_div_assoc] using u

theorem cap {c : ℝ} (v : 0 ≤ c) (n : ℕ) :
    (∑ j ∈ range n, weight c j) ≤ (exp (c/2)-1)^2 :=
  ((series c).summable.sum_le_tsum _ (fun i _ => div_nonneg (kernel_ge v i) (Nat.cast_nonneg _))).trans_eq (series c).tsum_eq

def charged (r : ℝ) (X i : ℕ) := ((Thin.exactCount X (i+2)).card:ℝ) * kernel r i

theorem part {r : ℝ} (v : 0 ≤ r) (X n : ℕ) :
    loss r X ≤ (∑ i ∈ range n, charged r X i) + (1/2:ℝ)^n * Soft.mass (2*r) X := by
  simp only [loss,Tail.total,Soft.mass,charged,Thin.exactCount,
    ←sum_boole,sum_mul,Finset.mul_sum]
  rw [sum_comm,←sum_add_distrib]
  apply sum_le_sum
  intro p _
  have t := cardFactors_pos_iff_one_lt.mpr (show 1 < p+2 by omega)
  generalize cardFactors (p+2) = k at t ⊢
  have u := fun i (_ : i ∈ range n) =>
    (show 0 ≤ (if k = i+2 then (1:ℝ) else 0) * kernel r i from
      mul_nonneg (by split <;> norm_num) (kernel_ge v _))
  have a : 0 ≤ (1/2:ℝ)^n * (2*r)^(k-1) := by positivity
  by_cases b : k = 1
  · rw [show deduction r k = 0 by rw [b,(first r).1]]
    exact add_nonneg (sum_nonneg u) a
  rw [deduction,if_neg b,add_zero]
  rcases lt_or_ge (k-2) n with h|h
  · refine le_add_of_le_of_nonneg ?_ a
    refine le_trans ?_ (single_le_sum u (mem_range.mpr h))
    rw [if_pos (by omega),one_mul,kernel,show k-2+1 = k-1 by omega]
  refine le_add_of_nonneg_of_le (sum_nonneg u) ((sub_le_self _ (by positivity)).trans ?_)
  have z := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
    (show n ≤ k-1 by omega)
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right z (pow_nonneg (by positivity : 0 ≤ 2*r) _))
  rw [←mul_pow,show 1/2*(2*r)=r by ring]

#print axioms cap
#print axioms part
end
end GapTwo.Moments
