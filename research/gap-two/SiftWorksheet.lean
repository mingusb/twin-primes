import SiftFeed

namespace GapTwo.Sift
open Strip Strip.Survivor Finset Filter Real Classical
open Strip.Triple
open ArithmeticFunction hiding log
open GapTwo.Chen GapTwo.Lift GapTwo.Moments
open scoped Topology
noncomputable section

set_option maxHeartbeats 1600000 in
theorem example_budget :
    0.4521445719424 < columnCap (1/2) 0.2 11 ∧
      columnCap (1/2) 0.2 11 < 0.4521445719425 := by
  unfold columnCap Composite.lower
  rw [Paired.subtotal_formula,Chen.leading_term]
  norm_num [Chen.account,Chen.fee,Chen.penalty,sum_range_succ,Lift.residual,Lift.gain,
    Nat.factorial,Lift.tri]

theorem example_ends :
    clears 0.2 1 1 (columnCap (1/2) 0.2 11) 0 0.0171757140287 ∧
    ¬clears 0.2 1 1 (columnCap (1/2) 0.2 11) 0 0.0171757140288 ∧
    ¬clears 1 1 1 (columnCap (1/2) 0.2 11) 0 0 := by
  obtain ⟨l,h⟩ := example_budget
  refine ⟨.inr (.inr ?_),?_,?_⟩
  · linarith only [h]
  · rintro (m|m|m)
    · norm_num [cap,min_def] at m
    · linarith only [l,m]
    · linarith only [l,m]
  · rintro (m|m|m)
    · norm_num [cap,min_def] at m
    · linarith only [l,m]
    · linarith only [l,m]

theorem worksheet :
    ∀ᶠ X : ℕ in atTop,
    ((full X).card:ℝ) ≤ 0.2*forecast X → Paired.gapAt X ≤ 0.2*resolution X →
    0.0171757140287*forecast X < (Soft.twins X).card := by
  filter_upwards [feed (by norm_num : (0:ℝ)<1/2) 0.2 11,first,eventually_gt_atTop 1] with X k f x
  intro a z
  rw [Composite.drop] at k
  rw [Paired.gapAt,ratioRate,←div_div] at z
  have h := (k z).trans (mul_lt_mul_of_pos_right example_budget.2 (Moving.positive x))
  rw [split_count] at h
  rw [split,tax] at f
  linarith only [a,f,h,Nat.cast_nonneg (α:=ℝ) (out X).card,Moving.positive x]

#print axioms example_budget
#print axioms example_ends
#print axioms worksheet
end
end GapTwo.Sift
