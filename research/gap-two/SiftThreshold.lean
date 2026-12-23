import SiftJoint

namespace GapTwo.Sift
open Strip Strip.Survivor Finset Filter Real Classical
open Strip.Triple
open ArithmeticFunction hiding log
open GapTwo.Chen GapTwo.Lift GapTwo.Moments
open scoped Topology
noncomputable section

def clears (b u n t g y : ℝ) : Prop :=
  cap b u n < 0.343248-y ∨ t-g ≤ 0.343248-y ∨ (t+b)/2 ≤ 0.343248-y

theorem unbounded_test {b u n t g y F H O T : ℝ}
    (a : allowed b u n t g F H O) (e : 0.343248 ≤ T+F+H/2)
    (h : clears b u n t g y) : y < T := by
  obtain ⟨i,j,w⟩ := projected a
  unfold clears at h
  rcases h with h|h|h <;> linarith only [i,j,w,e,h]

theorem exact_cut {b u n t g y : ℝ} (p : 0 ≤ b) (q : 0 ≤ u) (r : 0 ≤ n)
    (l : 0 ≤ g) (k : g < t) (v : 0 ≤ y) :
    (∀ T F H O : ℝ, 0 ≤ T → allowed b u n t g F H O →
      0.343248 ≤ T+F+H/2 → y < T) ↔ clears b u n t g y := by
  constructor
  · intro D
    by_contra h
    unfold clears at h
    push Not at h
    obtain ⟨e,a,d⟩ := h
    let z := max 0 (0.343248-y)
    have m : 0 ≤ cap b u n := by unfold cap;positivity
    have w := realize (z:=z) p q l (le_max_left _ _) (max_le m e)
      (max_lt (by linarith only [k]) a) (max_lt (by linarith only [l,k,p]) d)
    obtain ⟨F,H,O,x,tz⟩ := w
    exact lt_irrefl y (D y F H O v x (by linarith only [tz,show 0.343248-y ≤ z from le_max_right _ _]))
  exact fun h _ _ _ _ _ a e => unbounded_test a e h

theorem feasible {b u n t g : ℝ} (p : 0 ≤ b) (q : 0 ≤ u) (r : 0 ≤ n) (l : 0 ≤ g) :
    (∃ F H O, allowed b u n t g F H O) ↔ g < t := by
  constructor
  · rintro ⟨F,H,O,h⟩
    have m := (projected h).2.1
    linarith only [m,h.1,h.2.1]
  intro h
  exact ⟨0,0,g,by simp [allowed,p,q,r,l,h]⟩

#print axioms exact_cut
#print axioms feasible
#print axioms unbounded_test
end
end GapTwo.Sift
