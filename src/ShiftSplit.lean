import ShiftWidths

/-! The exact support split after the four-fold convolution identity.
The function w records base-x logarithms of factors, including units. -/
namespace PrimeWindows.FixedShift
open Finset Filter Real
noncomputable section

theorem classify {I : Type} (A U : Finset I) (w : I → ℝ) {t ε : ℝ}
    (h : Range t ε) (size : A.card ≤ 8)
    (pos : ∀ i ∈ A, 0 ≤ w i)
    (lo : 1/2 ≤ ∑ i ∈ A, w i) (hi : ∑ i ∈ A, w i ≤ 1)
    (cut : ∀ i ∈ U, w i ≤ 1/4) :
    (∃ i ∈ A, loss ε ≤ w i ∧ w i ≤ 1/4 ∧ Medium t ε (w i)) ∨
    ∃ B ⊆ A, 1 ≤ B.card ∧ B.card ≤ 3 ∧ Disjoint B U ∧
      (∀ i ∈ B, 1/4 < w i) ∧ (∀ i ∈ A, i ∉ B → w i < loss ε) := by
  classical
  by_cases found : ∃ i ∈ A, loss ε ≤ w i ∧ w i ≤ 1/4
  · obtain ⟨i,a,l,r⟩ := found
    exact Or.inl ⟨i,a,l,r,medium h l r⟩
  let B := A.filter fun i => 1/4 < w i
  have sub : B ⊆ A := filter_subset _ _
  have big : ∀ i ∈ B, 1/4 < w i := fun _ m => (mem_filter.mp m).2
  have little : ∀ i ∈ A, i ∉ B → w i < loss ε := by
    intro i a b
    exact lt_of_not_ge fun u => found ⟨i,a,u,le_of_not_gt fun v => b (mem_filter.mpr ⟨a,v⟩)⟩
  have ne : B.Nonempty := by
    by_contra empty
    have l := sum_le_sum (s:=A) (fun i a => (little i a (fun k => empty ⟨i,k⟩)).le)
    rw [sum_const,nsmul_eq_mul] at l
    have c : (A.card : ℝ) ≤ 8 := by exact_mod_cast size
    have q := mul_le_mul_of_nonneg_right c h.positive.le
    unfold loss at l
    linarith [h.lower,h.upper,h.positive]
  refine Or.inr ⟨B,sub,card_pos.mpr ne,?_,?_,big,little⟩
  · have l := sum_lt_sum_of_nonempty ne big
    have u : ∑ i ∈ B, w i ≤ ∑ i ∈ A, w i :=
      sum_le_sum_of_subset_of_nonneg sub fun i a _ => pos i a
    rw [sum_const,nsmul_eq_mul] at l
    have z : (B.card : ℝ) < 4 := by linarith
    exact Nat.le_of_lt_succ (by exact_mod_cast z)
  · exact disjoint_left.mpr fun i b a => (cut i a).not_gt (big i b)

#print axioms classify


end
end PrimeWindows.FixedShift
