import SiftLabel

namespace GapTwo.Sift
open Strip Strip.Survivor Finset Filter Real Classical
open Strip.Triple
open ArithmeticFunction hiding log
open GapTwo.Chen GapTwo.Lift GapTwo.Moments
open scoped Topology
noncomputable section

theorem total_cost (k X : ℕ) :
    (∑ p ∈ group k X, cost k X p) ≤ 2*score k X + (squares X).card + (special k X).card := by
  have r : ∑ p ∈ group k X, (if p ∈ duo k X then weight X p else 0) = score k X := by
    rw [←sum_filter,score,marked,inter_comm]
    congr 1
  have g (T : Finset ℕ) : (({p ∈ group k X | p ∈ T}).card:ℝ) ≤ T.card :=
    Nat.cast_le.mpr (card_le_card (fun _ i => (mem_filter.mp i).2))
  simp only [cost,sum_add_distrib,←Finset.mul_sum,r,sum_boole]
  linarith only [g (squares X),g (special k X)]

theorem collected (k : ℕ) : ∀ᶠ X : ℕ in atTop,
    2 * ((group k X).card:ℝ) ≤ totalHits k X + (2*score k X +
      (squares X).card + (special k X).card) := by
  filter_upwards [separate k,Pool.short k,eventually_ge_atTop 1] with X d s x
  refine le_trans ?_ (add_le_add le_rfl (total_cost k X))
  rw [group,card_biUnion d,Nat.cast_sum,Finset.mul_sum,totalHits,sum_biUnion d,←sum_add_distrib]
  exact sum_le_sum fun _ i => individual x i (s _ i).1 (s _ i).2

theorem lower (k : ℕ) : ∀ᶠ X : ℕ in atTop,
    (0.34325 * Chen.volume k X - 0.000002) * forecast X ≤ score k X := by
  filter_upwards [after_medium k,collected k,switched (covered k),square_bill] with X a b c d
  linarith only [a,b,c,d]

theorem first : ∀ᶠ X : ℕ in atTop, 0.343248 * forecast X ≤ score 0 X := by
  filter_upwards [lower 0,weight_floor 0,eventually_gt_atTop 1] with X h g x
  norm_num at g
  linarith only [h,mul_le_mul_of_nonneg_right g (Moving.positive x).le]

theorem scale {k : ℕ} (p : 0 < k) {c : ℝ} (l : c < 0.34325) :
    ∀ᶠ X : ℕ in atTop, c * Drift.scale X ^ k * forecast X ≤ k.factorial * score k X := by
  let d := (100000*c/34325+1)/2
  have h : c < 0.34325*d := by unfold d;linarith
  have a : d < 1 := by unfold d;linarith
  have g := (tendsto_pow_atTop p.ne').comp Drift.scale_limit
  filter_upwards [lower k,rich k a,eventually_gt_atTop 1,
      g.eventually (eventually_ge_atTop (0.000002*k.factorial/(0.34325*d-c)))]
    with X u r x e
  have v := (div_le_iff₀ (sub_pos.mpr h)).mp e
  change _ ≤ Drift.scale X ^ k * _ at v
  have t : c * Drift.scale X ^ k ≤ k.factorial * (0.34325*Chen.volume k X - 0.000002) := by
    linarith only [v,r]
  refine (mul_le_mul_of_nonneg_right t (Moving.positive x).le).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left u (Nat.cast_nonneg _)

#print axioms total_cost
#print axioms collected
#print axioms lower
#print axioms first
#print axioms scale
end
end GapTwo.Sift
