import Soft
import Mathlib.Analysis.SpecificLimits.Normed

/-! A bound that separates the choice of r from the distribution of
prime factors. The envelope vanishes at infinity, so its average over
prime starts vanishes by the transfer theorem. -/
namespace GapTwo.Soft
open Strip Finset Filter Real
open ArithmeticFunction hiding log
open scoped Topology
noncomputable section

def envelope (k : ℕ) : ℝ := 8 * (k * (1/2:ℝ)^k)

theorem envelope_limit : Tendsto (Tail.avg envelope) atTop (𝓝 0) := by
  apply Tail.transfer
  have h := (tendsto_self_mul_const_pow_of_lt_one (r:=(1/2:ℝ)) (by norm_num)
    (by norm_num)).const_mul 8
  rwa [mul_zero] at h

theorem row_cost {r : ℝ} (a : 0 ≤ r) (b : r ≤ 1/2) (n : ℕ) :
    (if Nat.Prime (n+2) then (1:ℝ) else 0) - weight r (cardFactors (n+2)) ≤
      r^2 * envelope (cardFactors (n+2)) := by
  have v := cardFactors_pos_iff_one_lt.mpr (show 1 < n+2 by omega)
  simp only [←cardFactors_eq_one_iff_prime]
  generalize cardFactors (n+2) = k at v ⊢
  by_cases c : k = 1 ∨ k = 2
  · rcases c with rfl | rfl <;> norm_num [envelope,weight] <;> positivity
  obtain ⟨j,rfl⟩ : ∃ j, k = j+3 := ⟨k-3,by omega⟩
  have l : j+3 ≠ 1 := by omega
  have t := pow_le_pow_left₀ a b j
  rw [if_neg l,weight,envelope,show j+3-1=j+2 by omega,pow_add r j 2,pow_add]
  push_cast
  have m := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left t (show (0:ℝ) ≤ (j:ℝ)+1 by positivity)) (sq_nonneg r)
  linarith only [m, mul_nonneg (sq_nonneg r) (show 0 ≤ (1/2:ℝ)^j by positivity)]

theorem total_cost {r : ℝ} (a : 0 ≤ r) (b : r ≤ 1/2) (X : ℕ) :
    ((twins X).card:ℝ) - score r X ≤ r^2 * Tail.total envelope X := by
  rw [score,Tail.total,Tail.total,twins,←sum_boole,←sum_sub_distrib,Finset.mul_sum]
  apply sum_le_sum
  intro p _
  exact row_cost a b p

#print axioms envelope_limit
#print axioms total_cost
end
end GapTwo.Soft
