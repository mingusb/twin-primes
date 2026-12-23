import LiftSpread

namespace GapTwo.Lift
open Strip Finset Filter Real Classical
noncomputable section

/-- Robust lower bound using the corner minimizing the combination. -/
theorem corner {x y z x₀ y₀ z₀ : ℝ} {k : ℕ} (p : 0 < k)
    (l : x ≤ x₀) (m : y₀ ≤ y) (h : z ≤ z₀) :
    blend (node k) (node (k+1)) x y z ≤ blend (node k) (node (k+1)) x₀ y₀ z₀ := by
  have w := node_pos k
  have v := node_pos (k+1)
  refine div_le_div_of_nonneg_right ?_ (mul_nonneg (sub_nonneg.mpr (node_lt p).le)
    (sub_nonneg.mpr (node_lt (show 0 < k+1 by omega)).le))
  exact add_le_add (sub_le_sub h (mul_le_mul_of_nonneg_left m (by positivity)))
    (mul_le_mul_of_nonneg_left l (by positivity))

theorem lower_observed {x y z u r : ℝ} {k d X : ℕ} (p : 0 < k) (a : 0 ≤ r)
    (l : |x - estimate (2*d+1) r X| ≤ u)
    (m : |y - estimate (2*d+1) (r/2) X| ≤ u)
    (h : |z - estimate (2*d+1) (r/2/2) X| ≤ u) :
    blend (node k) (node (k+1)) (x-u) (y+u) (z-u) ≤ ((Soft.twins X).card:ℝ) := by
  exact (corner p (by linarith only [(abs_le.mp l).2] : x-u ≤ estimate (2*d+1) r X)
    (by linarith only [(abs_le.mp m).1] : estimate (2*d+1) (r/2) X ≤ y+u)
    (by linarith only [(abs_le.mp h).2] : z-u ≤ estimate (2*d+1) (r/2/2) X)).trans
      (valid a p d X)

theorem direct {x y z : ℝ} {k : ℕ} (l : 0 < k) (p : x ≤ y) (q : z ≤ y) :
    blend (node k) (node (k+1)) x y z ≤ z := by
  have a := sub_pos.mpr (node_lt l)
  have b := sub_pos.mpr (node_lt (show 0 < k+1 by omega))
  have v := node_pos k
  have u := node_pos (k+1)
  have d := mul_nonneg (sub_nonneg.mpr q) (add_nonneg v.le (mul_nonneg u.le a.le))
  have g := mul_nonneg (sub_nonneg.mpr p) (mul_nonneg u.le v.le)
  rw [blend,div_le_iff₀ (mul_pos a b)]
  linarith only [d,g]

/-- The polynomial 1+32768t^4 at 1/2, 1/4, 1/8 and 1/16.
This is a coefficient example and makes no claim about any prime data. -/
theorem example_gain :
    let f := fun t : ℝ => 1 + 32768*t^4
    let x := 2*f (1/4)-f (1/2)
    let y := 2*f (1/8)-f (1/4)
    let z := 2*f (1/16)-f (1/8)
    x = -1791 ∧ y = -111 ∧ z = -6 ∧ bracket 4 x y z ∧
    blend (node 2) (node 3) x y z = -31 ∧ blend (node 4) (node 5) x y z = 1 := by
  norm_num [blend,bracket,node]

#print axioms lower_observed
#print axioms direct
#print axioms example_gain
end
end GapTwo.Lift
