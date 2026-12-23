import MirrorBounds

namespace GapTwo.Mirror
open Strip Strip.Survivor Finset Filter Real Classical
open ArithmeticFunction hiding log
open scoped Topology
noncomputable section

theorem window {P : Finset ℕ} (v : Tail.Good P) (D : ℕ) :
    span D - overhead P ≤ 2 * factor P * part P D ∧
    2 * factor P * part P D ≤ span D + 2 + log 2 := by
  induction P using Finset.induction_on generalizing D with
  | empty => simpa [overhead,factor] using base_bounds D
  | @insert q P j ih =>
    obtain ⟨a,p⟩ := v q (mem_insert_self _ _)
    obtain ⟨_,_,_,b⟩ := local_pos a
    have u := v.sub (subset_insert q P)
    have k := (factor_pos u).le
    rw [show factor (insert q P) = localC q * factor P by exact prod_insert j,
      show overhead (insert q P) = tax q + overhead P by exact sum_insert j,localC,tax]
    constructor
    · have h := lower_step p a j u (fun d => (ih u d).1) D
      rw [changeAt] at h
      have f := mul_le_mul_of_nonneg_left (ih u D).1 (local_pos a).2.1.le
      generalize (q:ℝ)⁻¹ = y at b h ⊢
      field_simp
      linarith only [h,f]
    refine le_trans ?_ (ih u D).2
    have g := mul_le_mul_of_nonneg_left (upper_step D p a j) k
    generalize (q:ℝ)⁻¹ = y at b g ⊢
    field_simp
    linarith only [g]

theorem factor_eq {q : ℕ} (a : 3 ≤ q) :
    localC q = 1 - 1/((q:ℝ)-1)^2 := by
  have b : 3 ≤ (q:ℝ) := by exact_mod_cast a
  have p : 0 < (q:ℝ)-1 := by linarith
  have u := (local_pos a).2.2.2
  have h : 0 < (q:ℝ) := by linarith
  rw [localC,Barrier.g]
  field_simp;ring

theorem tax_eq {q : ℕ} (a : 3 ≤ q) :
    tax q = log q / (((q:ℝ)-1)*(q-2)) := by
  have b : 3 ≤ (q:ℝ) := by exact_mod_cast a
  have p : 0 < (q:ℝ)-1 := by linarith
  have t : 0 < (q:ℝ)-2 := by linarith
  have h : 0 < (q:ℝ) := by linarith
  have v : 0 < (q:ℝ)-1-1 := by linarith
  rw [tax,costAt,Barrier.g,show 1-((q:ℝ)-1)⁻¹ = ((q:ℝ)-2)/(q-1) by field_simp; ring]
  field_simp;ring

theorem endpoints (D : ℕ) :
    span D - overhead (Barrier.head D) ≤ 2 * factor (Barrier.head D) * total D ∧
    2 * factor (Barrier.head D) * total D ≤ span D + 2 + log 2 := by
  rw [←end_eq D]
  exact window (Thin.good (Nat.cast_nonneg D)) D

#print axioms endpoints
#print axioms factor_eq
#print axioms tax_eq
end
end GapTwo.Mirror
