module
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section


/-! A lower bound on the cost of a whole family of upper estimates.
It concerns the full auxiliary square, not the prime-pair contribution.
The only analytic input is the matrix of inner products of the profile
and its coordinate integrals lifted to the product space. -/
namespace PrimeWindows.Gap.Trace
open Finset Classical
open scoped InnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

structure Marginals (F : E) (v : Fin 34 → E) (B I J R : ℝ) : Prop where
  full : ⟪F,F⟫_ℝ = I
  one : ∀ i, ⟪F,v i⟫_ℝ = J/34
  diag : ∀ i, ⟪v i,v i⟫_ℝ = B*(J/34)
  two : ∀ i j, i ≠ j → ⟪v i,v j⟫_ℝ = R

namespace Marginals
variable {F : E} {v : Fin 34 → E} {B I J R : ℝ} (s : Marginals F v B I J R)
include s

theorem gram :
    ⟪∑ i, v i, ∑ j, v j⟫_ℝ = B*J + 34*33*R := by
  have row (i : Fin 34) : ⟪v i,∑ j, v j⟫_ℝ = B*(J/34)+33*R := by
    rw [inner_sum]
    calc
      _ = ∑ j : Fin 34, ((if j = i then B*(J/34)-R else 0) + R) := by
        apply sum_congr rfl
        intro j _
        by_cases eq : j = i
        · subst j; rw [s.diag,ite_eq_left rfl,sub_add_cancel]
        simp [eq,s.two i j (Ne.symm eq)]
      _ = _ := by simp [sum_add_distrib]; ring
  rw [sum_inner]
  simp_rw [row]
  simp
  ring

theorem projection (a : ℝ) :
    (2*a-B)*J - a^2*I ≤ 34*33*R := by
  have h : ⟪F,∑ i, v i⟫_ℝ = J := by
    rw [inner_sum]
    simp_rw [s.one]
    simp
    ring
  have t := real_inner_self_nonneg (x := (∑ i, v i) - a • F)
  rw [inner_sub_left, inner_sub_right, inner_sub_right, s.gram,
    real_inner_smul_left,real_inner_smul_right,real_inner_smul_left,
    real_inner_smul_right, s.full,real_inner_comm F (∑ i, v i), h] at t
  linarith only [t]

theorem barrier (mass : B ≤ 0.2866) (bound : I ≤ 0.999999664309128073)
    (erased : 1.004420411563409463 ≤ J)
    {C : ℝ} (aux : 8*R ≤ C) : 0.00514077584225 < C := by
  have p := s.projection 1.00442075
  have nn : 0 ≤ J := le_trans (by norm_num) erased
  linarith only [p,bound,erased,aux,mul_le_mul_of_nonneg_right mass nn]

#print axioms gram
#print axioms projection
#print axioms barrier
end Marginals
end
end PrimeWindows.Gap.Trace
