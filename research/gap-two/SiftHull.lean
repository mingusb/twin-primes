import SiftClasses

namespace GapTwo.Sift
open Strip Strip.Survivor Finset Filter Real Classical
open Strip.Triple
open ArithmeticFunction hiding log
open GapTwo.Chen GapTwo.Lift GapTwo.Moments
open scoped Topology
noncomputable section

/-- Upper bound on the charge in units of M. b bounds the full group, u
the half group, and n all two-factor neighbors, including the discarded group. -/
def cap (b u n : ℝ) := min n (min (b+u/2) ((n+b)/2))

theorem cap_upper {B U b u n : ℝ} (p : 0 ≤ U) (h : B ≤ b) (k : U ≤ u)
    (e : B+U ≤ n) : B+U/2 ≤ cap b u n := by
  unfold cap
  exact le_min (by linarith only [p,e]) (le_min (by linarith only [h,k]) (by linarith only [e,h]))

theorem cap_attained {b u n : ℝ} (p : 0 ≤ b) (q : 0 ≤ u) (r : 0 ≤ n) :
    ∃ B U : ℝ, 0 ≤ B ∧ 0 ≤ U ∧ B ≤ b ∧ U ≤ u ∧ B+U ≤ n ∧ B+U/2 = cap b u n := by
  let B := min n b
  let U := min u (n-B)
  have l : B ≤ n := min_le_left _ _
  have d : B ≤ b := min_le_right _ _
  have w : 0 ≤ U := le_min q (sub_nonneg.mpr l)
  have a : U ≤ u := min_le_left _ _
  have f : B+U ≤ n := by linarith only [show U ≤ n-B from min_le_right _ _]
  refine ⟨B,U,le_min r p,w,d,a,f,le_antisymm (cap_upper w d a f) ?_⟩
  rcases le_total n b with h|h
  · have e : B = n := min_eq_left h
    exact (min_le_left _ _).trans (by linarith)
  have e : B = b := min_eq_right h
  apply le_trans (min_le_right _ _)
  rcases le_total u (n-B) with k|k
  · have j : U = u := min_eq_left k
    exact (min_le_left _ _).trans (by linarith only [e,j])
  have j : U = n-B := min_eq_right k
  exact (min_le_right _ _).trans (by linarith only [e,j])

/-- Sharp for the three real upper bounds and one weighted lower bound only. -/
theorem criterion {b u n y : ℝ} (p : 0 ≤ b) (q : 0 ≤ u) (r : 0 ≤ n) (l : 0 ≤ y) :
    (∀ T B U : ℝ, 0 ≤ T → 0 ≤ B → 0 ≤ U → B ≤ b → U ≤ u → B+U ≤ n →
      0.343248 ≤ T+B+U/2 → y < T) ↔ y < 0.343248-cap b u n := by
  constructor
  · intro g
    obtain ⟨B,U,a,d,e,f,i,j⟩ := cap_attained p q r
    have h := g (max 0 (0.343248-cap b u n)) B U (le_max_left _ _) a d e f i
      (by linarith only [j,le_max_right (0:ℝ) (0.343248-cap b u n)])
    exact (lt_max_iff.mp h).resolve_left (not_lt.mpr l)
  intro v T B U _ _ a d e f i
  linarith only [v,cap_upper a d e f,i]

#print axioms cap_upper
#print axioms cap_attained
#print axioms criterion
end
end GapTwo.Sift
