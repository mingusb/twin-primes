import SiftRebate

namespace GapTwo.Sift
open Strip Strip.Survivor Finset Filter Real Classical
open Strip.Triple
open ArithmeticFunction hiding log
open GapTwo.Chen GapTwo.Lift GapTwo.Moments
open scoped Topology
noncomputable section

/-- An upper bound for a drop yields an upper bound for the entire
two-factor column, before using any guess at the twin count. -/
theorem whole_column {a k : ℝ} (p : 0 < a) (h : k < Composite.allowance a 0)
    (d : ℝ) : ∀ᶠ X : ℕ in atTop, Composite.drop a X ≤ d * resolution X →
      ((countAt X 1):ℝ) < (2*d/a-k) * forecast X := by
  have t : 2*d/a < Composite.allowance a (2*d/a-k) := by
    unfold Composite.allowance at *
    linarith only [h]
  obtain ⟨b,c,u,v,e⟩ := Composite.usable p t
  filter_upwards [Composite.partners p u v,e,Drift.scale_limit.eventually (eventually_gt_atTop 0),
    eventually_gt_atTop 1] with X H h₀ l x
  intro m
  by_contra! f
  have w := Composite.algebra p l (Moving.positive x) (le_refl 0) (by rwa [zero_add]) H h₀
  rw [zero_add] at w
  have y := w.trans_le (mul_le_mul_of_nonneg_left m (by positivity))
  rw [resolution] at y
  exact y.ne (by field_simp)

theorem column_fixed (d : ℝ) :
    ∀ᶠ X : ℕ in atTop, Paired.gapAt X ≤ d * resolution X →
      ((countAt X 1):ℝ) < (4*d-0.347855428057) * forecast X := by
  have t := Composite.decimal.1
  have h : 0.347855428057 < Composite.allowance (1/2) 0 := by
    unfold Composite.allowance at *
    linarith only [t]
  filter_upwards [whole_column (by norm_num : (0:ℝ)<1/2) h d] with X g
  rw [Composite.drop,show 2*d/(1/2)=4*d by ring] at g
  rw [Paired.gapAt,ratioRate,←div_div]
  exact g

theorem split_count (X : ℕ) :
    ((countAt X 1):ℝ) = ((full X).card:ℝ)+(half X).card+(out X).card := by
  have t := partition X
  unfold tax gain at t
  linarith only [t]

#print axioms whole_column
#print axioms column_fixed
#print axioms split_count
end
end GapTwo.Sift
