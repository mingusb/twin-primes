import GapSigned

/-! A lower bound on the price given by a pair of coordinate averages.
In a product cube, P i is averaging over site i, Q i removes this mean
and m is squared norm. The proof only needs a norm split and commutation.
Neither independence of actual primes nor any statement about their
pair frequency is assumed or concluded. -/
namespace PrimeWindows.Gap
open Finset
noncomputable section

structure SplitSystem (ι E : Type*) where
  m : E → ℝ
  P : ι → E → E
  Q : ι → E → E
  nonneg : ∀ x, 0 ≤ m x
  split : ∀ i x, m x = m (P i x) + m (Q i x)
  commute : ∀ i j x, i ≠ j → P i (P j x) = P j (P i x)
  residual : ∀ i j x, i ≠ j → P i (Q j x) = Q j (P i x)

namespace SplitSystem
variable {ι E : Type*} [DecidableEq ι] (c : SplitSystem ι E)

def one (s : Finset ι) (x : E) : ℝ := ∑ i ∈ s, c.m (c.P i x)
def two (s : Finset ι) (x : E) : ℝ :=
  ∑ i ∈ s, ∑ j ∈ s, if i = j then 0 else c.m (c.P i (c.P j x))

omit [DecidableEq ι] in
theorem split_one {i : ι} {s : Finset ι} (hi : i ∉ s) (x : E) :
    c.one s x = c.one s (c.P i x) + c.one s (c.Q i x) := by
  unfold one
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro j hj
  have h : j ≠ i := fun e => hi (e ▸ hj)
  rw [c.commute j i _ h,c.residual j i _ h]
  exact c.split _ _

theorem split_two {i : ι} {s : Finset ι} (hi : i ∉ s) (x : E) :
    c.two s x = c.two s (c.P i x) + c.two s (c.Q i x) := by
  unfold two
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro j hj
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro l hl
  have h : j ≠ i := fun e => hi (e ▸ hj)
  have g : l ≠ i := fun e => hi (e ▸ hl)
  by_cases b : j = l
  · simp only [ite_eq_left b,add_zero]
  simp only [ite_eq_right b]
  rw [c.commute l i _ g,c.residual l i _ g,c.commute j i _ h,c.residual j i _ h]
  exact c.split _ _

theorem insert_two {i : ι} {s : Finset ι} (hi : i ∉ s) (x : E) :
    c.two (insert i s) x = c.two s x + 2*c.one s (c.P i x) := by
  unfold two one
  rw [sum_insert hi]
  simp_rw [sum_insert hi]
  rw [sum_add_distrib (s := s)]
  have a : (∑ j ∈ s, if i = j then (0:ℝ) else c.m (c.P i (c.P j x))) =
      ∑ j ∈ s, c.m (c.P j (c.P i x)) := by
    refine sum_congr rfl fun j hj => ?_
    have h : i ≠ j := fun e => hi (e.symm ▸ hj)
    rw [ite_eq_right h,c.commute i j x h]
  have b : (∑ j ∈ s, if j = i then (0:ℝ) else c.m (c.P j (c.P i x))) =
      ∑ j ∈ s, c.m (c.P j (c.P i x)) := by
    refine sum_congr rfl fun j hj => ?_
    rw [ite_eq_right (show j ≠ i from fun e => hi (e ▸ hj))]
  rw [a,b,ite_true]
  ring

/-- Each averaging projection contributes zero or one on a common
eigenspace. The induction avoids constructing any eigenbasis. -/
theorem integer_bound (s : Finset ι) (x : E) (k : ℤ) :
    2*(k:ℝ)*c.one s x ≤ c.two s x + k*((k:ℝ)+1)*c.m x := by
  induction s using Finset.induction_on generalizing k x with
  | empty =>
    have z : 0 ≤ (k:ℝ)*((k:ℝ)+1) := by
      rcases le_or_gt 0 k with h|h
      · have h' : (0:ℝ) ≤ k := by exact_mod_cast h
        exact mul_nonneg h' (by linarith)
      · have h' : (k:ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
        exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    simpa [one,two] using mul_nonneg z (c.nonneg x)
  | @insert i s hi ih =>
    have h := ih (c.P i x) (k-1)
    push_cast at h
    have g := ih (c.Q i x) k
    have o : c.one (insert i s) x = c.m (c.P i x) + c.one s x := sum_insert hi
    rw [o,c.insert_two hi,c.split_one hi,c.split_two hi,c.split i x]
    linarith only [h,g]

/-- Tensor cube with one-coordinate mass L. A and B count each
erased site and each ordered pair of different erased sites once. -/
theorem physical (s : Finset ι) (x : E) (k : ℤ) {A B L : ℝ}
    (first : A = L*c.one s x) (second : B = L^2*c.two s x) :
    2*k*L*A-k*((k:ℝ)+1)*L^2*c.m x ≤ B := by
  rw [first,second]
  linarith only [mul_le_mul_of_nonneg_left (c.integer_bound s x k) (sq_nonneg L)]

#print axioms integer_bound
#print axioms physical
end SplitSystem
end
end PrimeWindows.Gap
