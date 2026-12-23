import ScreenHalf

namespace GapTwo.Screen
open Strip Strip.Survivor Finset Filter Real Classical
open ArithmeticFunction hiding log
open scoped Topology
open MathlibNt.SieveTheory.BombieriVinogradov
open AnalyticNumberTheory.Sieve (unitResidues)
open MathlibNt.SieveTheory.LiuWeight AnalyticNumberTheory.LargeSieve.PanPrincipal
open GapTwo.Mirror
noncomputable section

open Polynomial

/-- A real quadratic that vanishes at the specified complex number and its conjugate. -/
def pair (z : ℂ) : Polynomial ℝ := X^2 - C (2*z.re) * X + C (Complex.normSq z)
def vanish (A : Finset ℂ) : Polynomial ℝ := (1-X) * ∏ z ∈ A, pair z

theorem pair_zero (z : ℂ) : aeval z (pair z) = 0 := by
  simp only [pair,map_add,map_sub,map_mul,map_pow,aeval_X,aeval_C,Complex.coe_algebraMap]
  apply Complex.ext <;>
    simp [pow_two,Complex.normSq_apply,Complex.mul_re,Complex.mul_im] <;> ring

theorem vanishing (A : Finset ℂ) :
    aeval (1:ℂ) (vanish A) = 0 ∧ ∀ z ∈ A, aeval z (vanish A) = 0 := by
  constructor
  · simp [vanish]
  intro z h
  rw [vanish,map_mul,map_prod,prod_eq_zero h (pair_zero z),mul_zero]

theorem first_pos (A : Finset ℂ) (b : ∀ z ∈ A, z ≠ 0) :
    0 < (vanish A).coeff 0 := by
  rw [coeff_zero_eq_eval_zero,vanish,eval_mul,eval_sub,eval_X,eval_one,sub_zero,one_mul,eval_prod]
  refine prod_pos fun z m => ?_
  simpa [pair] using Complex.normSq_pos.mpr (b z m)

theorem vanish_degree (A : Finset ℂ) :
    (vanish A).natDegree ≤ 1 + 2*A.card := by
  unfold vanish
  refine natDegree_mul_le.trans (Nat.add_le_add ?_ ((natDegree_prod_le _ _).trans ?_))
  · exact (natDegree_sub_le _ _).trans (by simp)
  · have l (z : ℂ) : (pair z).natDegree ≤ 2 := by
      unfold pair
      refine (natDegree_add_le _ _).trans (max_le ((natDegree_sub_le _ _).trans
        (max_le (by simp) (natDegree_mul_le.trans (by rw [natDegree_C,natDegree_X];decide)))) (by simp))
    simpa [mul_comm] using sum_le_sum (s:=A) (fun z _ => l z)

def reading (n : ℕ) (c : ℕ → ℝ) (z : ℂ) := ∑ i ∈ range n, (c i : ℂ) * z^i

theorem polynomial_reading {n : ℕ} (p : Polynomial ℝ) (v : p.natDegree < n) (z : ℂ) :
    reading n p.coeff z = aeval z p := by
  have q := congrArg (aeval z) (p.as_sum_range_C_mul_X_pow' v)
  rw [map_sum] at q
  simpa only [reading,map_mul,map_pow,aeval_X,aeval_C,Complex.coe_algebraMap] using q.symm

#print axioms pair_zero
#print axioms vanishing
#print axioms first_pos
#print axioms vanish_degree
#print axioms polynomial_reading
end
end GapTwo.Screen
