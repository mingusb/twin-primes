import CrossPrice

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

theorem tail {a : ℝ} (p : 0<a) (j : ℕ) :
    ∀ᶠ X : ℕ in atTop, ∀ R ⊆ primes X,
      1 + (∑ q ∈ R, charge j (a/Drift.scale X) (carry X q)) <
        P.C * P.price j a * (resolution X / Drift.scale X) := by
  have h : 0<P.C * P.price j a/2 := half_pos (mul_pos P.slack (P.price_pos p _))
  filter_upwards [reserve_tail p h j,longer.eventually
    (eventually_gt_atTop (1/(P.C * P.price j a/2)))] with X u g
  intro R v
  rw [div_lt_iff₀ h,mul_comm] at g
  linarith only [p,u R v,g]

theorem below {a : ℝ} (p : 0<a) {d : ℕ} (h : P.m ≤ 2*d+1) :
    ∀ᶠ X : ℕ in atTop,
      omitted X (P.tableAt X) (2*d+1) (a/Drift.scale X) + 1 <
        P.price (2*d+1) a * resolution X := by
  let j := 2*d+1
  filter_upwards [P.tail p j,P.feasible,goes.eventually (eventually_gt_atTop j),P.scale_ok,
    Drift.scale_limit.eventually (eventually_gt_atTop 0),eventually_gt_atTop 1] with X r e w g l x
  obtain ⟨R,E⟩ := e.1
  rw [all_columns,E.formula,sum_range_succ']
  have H (q : ℕ) : carry X q ≠ 0 := by unfold carry;omega
  simp only [id_eq,deductionAt, Nat.succ_ne_zero,if_false,H,if_true,mul_zero,add_zero,stock]
  have u := P.cost h x l g.1 p w
  rw [PlanAt.g, sub_mul,one_mul] at u
  rw [show P.C / Drift.scale X * (P.price (2*d+1) a * resolution X) =
    P.C * P.price (2*d+1) a * (resolution X / Drift.scale X) by ring] at u
  unfold j at *
  linarith only [r R E.subset,u]

theorem deficit {a b : ℝ} (p : 0<a) {d : ℕ} (h : P.m ≤ 2*d+1)
    (v : P.price (2*d+1) a ≤ P.y+b) :
    ∀ᶠ X : ℕ in atTop,
    -extrapolate (sample X (P.tableAt X)) (2*d+1) (a/Drift.scale X) ≤ b*resolution X := by
  filter_upwards [P.below p h,P.zero_count,long.eventually (eventually_gt_atTop 0)] with X e r u
  rw [omitted] at e
  linarith only [e,r.2,mul_le_mul_of_nonneg_right v u.le]

end PlanAt

#print axioms PlanAt.tail
#print axioms PlanAt.below
#print axioms PlanAt.deficit
end
end GapTwo.Cross
