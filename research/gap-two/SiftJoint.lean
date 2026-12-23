import SiftBudget

namespace GapTwo.Sift
open Strip Strip.Survivor Finset Filter Real Classical
open Strip.Triple
open ArithmeticFunction hiding log
open GapTwo.Chen GapTwo.Lift GapTwo.Moments
open scoped Topology
noncomputable section

/-- F, H and O are the normalized counts of full, half and excluded
misses. t is a *strict* bound on all three together. -/
def allowed (b u n t g F H O : ℝ) : Prop :=
  0 ≤ F ∧ 0 ≤ H ∧ 0 ≤ O ∧ F ≤ b ∧ H ≤ u ∧ F+H ≤ n ∧
    F+H+O < t ∧ g ≤ O+H/2

theorem projected {b u n t g F H O : ℝ} (m : allowed b u n t g F H O) :
    F+H/2 ≤ cap b u n ∧ F+H/2 < t-g ∧ F+H/2 < (t+b)/2 := by
  obtain ⟨_,v,w,i,j,k,h,l⟩ := m
  exact ⟨cap_upper v i j k,by linarith only [h,l],by linarith only [h,i,w]⟩

/-- Projecting away the group sizes loses no information for questions
about the total charge. The cheapest way to realize a charge spends
the full-price allowance first. -/
theorem realize {b u n t g z : ℝ} (p : 0 ≤ b) (q : 0 ≤ u) (v₀ : 0 ≤ g) (e : 0 ≤ z)
    (a : z ≤ cap b u n) (c : z < t-g) (d : z < (t+b)/2) :
    ∃ F H O, allowed b u n t g F H O ∧ F+H/2 = z := by
  rw [cap,le_min_iff,le_min_iff] at a
  obtain ⟨m,i,j⟩ := a
  let F := min b z
  let H := 2*(z-F)
  let O := max 0 (g-H/2)
  have f : 0 ≤ F := le_min p e
  have l : F ≤ b := min_le_left _ _
  have h : 0 ≤ H := mul_nonneg (by norm_num) (sub_nonneg.mpr (min_le_right _ _))
  have r : 0 ≤ O := le_max_left _ _
  have s : g-H/2 ≤ O := le_max_right _ _
  have v : F+H/2 = z := by unfold H;ring
  have w : H ≤ u ∧ F+H ≤ n ∧ F+H < t := by
    rcases le_total b z with k|k
    · have a : F = b := min_eq_left k
      constructor
      · linarith only [a,i,v]
      exact ⟨by linarith only [a,j,v],by linarith only [a,d,v]⟩
    have a : F = z := min_eq_right k
    constructor
    · linarith only [a,q,v]
    exact ⟨by linarith only [a,m,v],by linarith only [a,c,v,v₀]⟩
  refine ⟨F,H,O,⟨f,h,r,l,w.1,w.2.1,?_,by linarith only [s]⟩,v⟩
  rw [show O = max 0 (g-H/2) from rfl,add_max,max_lt_iff,add_zero]
  exact ⟨w.2.2,by linarith only [v,c]⟩

#print axioms projected
#print axioms realize
end
end GapTwo.Sift
