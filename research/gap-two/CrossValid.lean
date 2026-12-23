import CrossLayout

namespace GapTwo.Cross
open Strip Strip.Survivor Finset Filter Real Classical
open GapTwo.Chen hiding charge depth
open GapTwo.Lift hiding charge depth target
open GapTwo.Moments
open GapTwo.Profile
open ArithmeticFunction hiding log
open scoped Topology
open GapTwo.Paired
noncomputable section

namespace PlanAt
variable (P : PlanAt)

theorem ahead (k : ℕ) {c : ℝ} (p : c < 0.34325) (q : k ≠ P.m) :
    ∀ᶠ X : ℕ in atTop, c*unitAt k X ≤ (P.count X k:ℝ) := by
  by_cases u : k+1=P.m
  · filter_upwards [previous (C:=P.C*P.z) k P.part,large_unit k,
      Drift.scale_limit.eventually (eventually_gt_atTop 0)] with X h g w
    rw [count,if_pos u,left,←u]
    have e := Nat.le_ceil (target X k)
    rw [request,target_units] at h
    rw [target_units] at e
    exact (mul_le_mul_of_nonneg_right p.le (w.le.trans g)).trans
      (e.trans (Nat.cast_le.mpr h))
  filter_upwards [portion_ge (C:=P.C*0.34325) k p] with X h
  rw [count,if_neg u,if_neg q,left]
  exact h

theorem together {c : ℝ} (p : c < 0.34325) :
    ∀ᶠ X : ℕ in atTop, c*unitAt P.m X ≤ (P.count X (P.m-1):ℝ)+P.count X P.m := by
  let w := (0.34325-c)/2
  have a : P.z-w < P.z := by unfold w;linarith
  have b : (0.34325-P.z)-w < 0.34325-P.z := by unfold w;linarith
  filter_upwards [portion_ge (C:=P.C*P.z) P.m a,
    portion_ge (C:=P.C*(0.34325-P.z)) P.m b] with X h g
  have t := P.pos
  rw [count,if_pos (by omega : P.m-1+1=P.m),count,if_neg (by omega : P.m+1≠P.m),
    if_pos rfl,left,left]
  exact le_trans (le_of_eq (by unfold w;ring)) (add_le_add h g)

theorem covers : supply P.tableAt := by
  intro k v c p
  have r : ∀ᶠ X : ℕ in atTop, c*unitAt k X ≤ (P.count X (k-1):ℝ)+P.count X k := by
    by_cases h : k=P.m
    · subst k; exact P.together p
    filter_upwards [P.ahead k p h] with X u
    exact u.trans (le_add_of_nonneg_left (Nat.cast_nonneg _))
  filter_upwards [r,P.feasible,goes.eventually (eventually_gt_atTop k)] with X w e l
  rw [P.contents e.1 l.le,P.contents e.1 (show k+1≤depth X from l),
    stock,show P.stock X k=P.count X (k-1) by
      obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero v.ne'
      rfl]
  exact le_trans (le_of_eq (by unfold unitAt;ring)) w

theorem base : baseCheck P.tableAt 0.343248 := by
  filter_upwards [P.ahead 0 (by norm_num : (0.343248:ℝ) < 0.34325) P.pos.ne,
    P.feasible,goes.eventually (eventually_ge_atTop 1)] with X w e l
  rw [P.contents e.1 l,stock]
  simpa [unitAt] using w.trans (le_add_of_nonneg_left (Nat.cast_nonneg (bin X (P.tableAt X) 0)))

theorem accepted : Multi.checks P.tableAt 0.343248 := ⟨P.covers,P.similar,P.base⟩

theorem zero_count :
    ∀ᶠ X : ℕ in atTop, (bin X (P.tableAt X) 0:ℝ) ≤ P.y*resolution X ∧
      P.y*resolution X < (bin X (P.tableAt X) 0:ℝ)+1 := by
  filter_upwards [P.feasible,long.eventually (eventually_ge_atTop 0)] with X e l
  rw [P.contents e.1 (Nat.zero_le _),stock]
  exact ⟨Nat.floor_le (mul_nonneg P.amount l),Nat.lt_floor_add_one _⟩

end PlanAt

#print axioms PlanAt.ahead
#print axioms PlanAt.together
#print axioms PlanAt.covers
#print axioms PlanAt.base
#print axioms PlanAt.accepted
#print axioms PlanAt.zero_count
end
end GapTwo.Cross
