import GapInsertion
import Mathlib.Analysis.Real.Sqrt

/-! Cauchy on disjoint sets. The inputs use the same scale for the
mass, the second mass and the signed linear error. -/
namespace PrimeWindows.Gap.Split
open Finset Classical
noncomputable section


def expense (v p : ℝ) := Real.sqrt (34*v*p)

theorem cap {e v p a b : ℝ} (z : 0 ≤ v) (r : 0 ≤ p)
    (x : v ≤ a) (y : p ≤ b) (q : e^2 ≤ 34*v*p) : e ≤ expense a b := by
  rw [expense]
  exact Real.le_sqrt_of_sq_le (q.trans
    (mul_le_mul (by gcongr) y r (mul_nonneg (by norm_num) (z.trans x))))

theorem pool {α : Type*} (s : Finset α) (v p : α → ℝ)
    (nv : ∀ i ∈ s, 0 ≤ v i) (np : ∀ i ∈ s, 0 ≤ p i) :
    ∑ i ∈ s, expense (v i) (p i) ≤ expense (∑ i ∈ s, v i) (∑ i ∈ s, p i) := by
  apply Real.le_sqrt_of_sq_le
  rw [mul_sum _ _ (34 : ℝ)]
  refine sum_sq_le_sum_mul_sum_of_sq_le_mul s
    (fun i hi => mul_nonneg (show (0:ℝ) ≤ 34 by norm_num) (nv i hi)) np ?_
  intro i hi
  exact (Real.sq_sqrt (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ 34 by norm_num) (nv i hi)) (np i hi))).le

theorem partition {α : Type*} (s : Finset α) (cut : α → Prop)
    (v p e : α → ℝ) {a b c d : ℝ}
    (nv : ∀ i ∈ s, 0 ≤ v i) (np : ∀ i ∈ s, 0 ≤ p i)
    (h : ∀ i ∈ s, e i ^ 2 ≤ 34*v i*p i)
    (la : ∑ i ∈ s with cut i, v i ≤ a)
    (lb : ∑ i ∈ s with cut i, p i ≤ b)
    (gc : ∑ i ∈ s with ¬ cut i, v i ≤ c)
    (gd : ∑ i ∈ s with ¬ cut i, p i ≤ d) :
    ∑ i ∈ s, e i ≤ expense a b + expense c d := by
  have estimate (t : Finset α) (sub : t ⊆ s) {x y : ℝ}
      (vx : ∑ i ∈ t, v i ≤ x) (py : ∑ i ∈ t, p i ≤ y) :
      ∑ i ∈ t, e i ≤ expense x y := by
    have zv := fun i hi => nv i (sub hi)
    have zp := fun i hi => np i (sub hi)
    apply cap (sum_nonneg zv) (sum_nonneg zp) vx py
    rw [mul_sum _ _ (34 : ℝ)]
    exact sum_sq_le_sum_mul_sum_of_sq_le_mul t
      (fun i hi => mul_nonneg (by norm_num) (zv i hi)) zp (fun i hi => h i (sub hi))
  rw [← sum_filter_add_sum_filter_not s cut e]
  exact add_le_add (estimate _ (filter_subset _ _) la lb) (estimate _ (filter_subset _ _) gc gd)

#print axioms cap
#print axioms pool
#print axioms partition

end
end PrimeWindows.Gap.Split
