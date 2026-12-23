module
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Tactic.Ring

@[expose] public section


namespace DistributionGuard
open Finset
variable {I J K : Type*} [Field K]

def loss (s : Finset I) (x t : I → K) := ∑ i ∈ s, (x i - t i)^2

/-- The change in squared error is affine in the unknown distribution. -/
theorem change (s : Finset I) (r : Finset J) (x y t : I → K)
    (v : J → I → K) (w : J → K) (one : ∑ j ∈ r, w j = 1)
    (mix : ∀ i ∈ s, t i = ∑ j ∈ r, w j * v j i) :
    loss s y t - loss s x t =
      ∑ j ∈ r, w j * (loss s y (v j) - loss s x (v j)) := by
  unfold loss
  simp only [← sum_sub_distrib, mul_sum]
  rw [sum_comm (s := r) (t := s)]
  refine sum_congr rfl fun i hi => ?_
  calc
    _ = (∑ j ∈ r, w j) * (y i ^ 2 - x i ^ 2) +
        (∑ j ∈ r, w j * v j i) * (2 * (x i - y i)) := by
          rw [one, ← mix i hi]
          ring
    _ = _ := by
      rw [sum_mul, sum_mul, ← sum_add_distrib]
      exact sum_congr rfl fun j _ => by ring

variable [LinearOrder K] [IsStrictOrderedRing K]

/-- The candidate y may come from any combination of estimates. -/
theorem safe (s : Finset I) (r : Finset J) (x y t : I → K)
    (v : J → I → K) (w : J → K) (one : ∑ j ∈ r, w j = 1)
    (pos : ∀ j ∈ r, 0 ≤ w j)
    (mix : ∀ i ∈ s, t i = ∑ j ∈ r, w j * v j i)
    (test : ∀ j ∈ r, loss s y (v j) ≤ loss s x (v j)) :
    loss s y t ≤ loss s x t := by
  apply sub_nonpos.mp
  rw [change s r x y t v w one mix]
  exact sum_nonpos fun j hj =>
    mul_nonpos_of_nonneg_of_nonpos (pos j hj) (sub_nonpos.mpr (test j hj))


#print axioms safe
end DistributionGuard
