module
public import Mathlib.Algebra.Order.Group.Abs

@[expose] public section


namespace FactUpdate

variable {R : Type*} [AddCommGroup R] [LinearOrder R] [IsOrderedAddMonoid R]

/-- A previously proved interval for the same target. -/
def clip (x : R) (f : R × R) := min (max x f.1) f.2

theorem safe (x t : R) (f : R × R) (ok : f.1 ≤ t ∧ t ≤ f.2) :
    |clip x f - t| ≤ |x - t| := by
  obtain ⟨lo, hi⟩ := ok
  unfold clip
  rcases le_total x f.1 with h | h
  · rw [max_eq_right h, min_eq_left (lo.trans hi),
        abs_of_nonpos (sub_nonpos.mpr lo),
        abs_of_nonpos (sub_nonpos.mpr (h.trans lo))]
    exact neg_le_neg (sub_le_sub h le_rfl)
  rw [max_eq_left h]
  rcases le_total x f.2 with g | g
  · rw [min_eq_left g]
  rw [min_eq_right g, abs_of_nonneg (sub_nonneg.mpr hi),
      abs_of_nonneg (sub_nonneg.mpr (hi.trans g))]
  exact sub_le_sub g le_rfl


#print axioms safe
end FactUpdate

