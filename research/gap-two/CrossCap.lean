import CrossSlack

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

theorem bill {j : ℕ} {b : ℝ} (p : 0<b) (h : P.m ≤ j) (t : j=P.m → P.z ≤ b) :
    ∀ᶠ X : ℕ in atTop, (bin X (P.tableAt X) j:ℝ) ≤
      (b-P.C*P.z/Drift.scale X)*unitAt j X := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (P.pos.trans_le h).ne'
  filter_upwards [P.feasible,goes.eventually (eventually_gt_atTop k),
    previous (C:=P.C*P.z) k p,portion_le (C:=P.C*P.z) (k+1) p,
    P.scale_ok,Drift.scale_limit.eventually (eventually_gt_atTop 0),
    eventually_gt_atTop 1] with X e u a l w g x
  rw [P.contents e.1 u,stock,count]
  refine le_trans (Nat.cast_le.mpr ?_) l
  split
  next r =>
    rw [left,←r,portion,portion]
    exact Nat.floor_mono (mul_le_mul_of_nonneg_right
      (sub_le_sub_right (t r) _) (units x g _))
  next =>
    refine le_trans ?_ a
    split
    next r =>
      rw [r]
      exact (Nat.le_add_left _ _).trans (P.split x g w)
    exact P.ordinary x g w k

theorem capped {a v : ℝ} (p : 0<a) (q : 0<v) {d : ℕ} (h : P.m ≤ 2*d+1)
    (t : 2*d+1=P.m → P.z ≤ a*v / Chen.term (2*d+1) a (2*d+1))
    (e : 2*a*P.price (2*d+1) a ≤ P.C*P.z*Chen.term (2*d+1) a (2*d+1)) :
    ∀ᶠ X : ℕ in atTop, dropAt (sample X (P.tableAt X)) (2*d+1) (a/Drift.scale X)
      ≤ v*forecast X := by
  let j := 2*d+1
  have f := lead_positive p j
  have r : 0<a*v/Chen.term j a j := div_pos (mul_pos p q) f
  filter_upwards [P.bill r h t,P.below p h,Drift.scale_limit.eventually (eventually_gt_atTop 0),
    eventually_gt_atTop 1] with X G F l x
  let s := P.tableAt X
  have y : 0<a/Drift.scale X := by positivity
  have A := drop_bill d X s y.le
  have o := (lt_add_one _).trans F
  have b := mul_le_mul_of_nonneg_right G (charge_bounds y.le j (Nat.succ_pos j)).1
  rw [mul_assoc,value_at j l] at b
  apply le_of_mul_le_mul_left _ y
  exact (A.trans (add_le_add b (mul_le_mul_of_nonneg_left o.le (by positivity)))).trans
    (paid l (Moving.positive x).le (div_mul_cancel₀ _ f.ne').le e)

end PlanAt

#print axioms PlanAt.bill
#print axioms PlanAt.capped
end
end GapTwo.Cross
