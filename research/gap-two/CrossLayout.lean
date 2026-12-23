import CrossBudget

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

theorem fits : ∀ᶠ X : ℕ in atTop, ∑ k ∈ range (depth X+1), P.stock X k ≤
    ∑ k ∈ range (depth X), request X k := by
  filter_upwards [P.room (P.m-1),P.scale_ok,goes.eventually (eventually_gt_atTop P.m),
    Drift.scale_limit.eventually (eventually_gt_atTop 0),eventually_gt_atTop 1] with X t u s l x
  have hm := P.pos
  let S := range (depth X)
  have a : P.m ∈ S := mem_range.mpr s
  have b : P.m-1 ∈ S.erase P.m := mem_erase.mpr ⟨by omega,mem_range.mpr (by omega)⟩
  rw [sum_range_succ',stock,←add_sum_erase _ _ a,←add_sum_erase _ (request X) a,
    ←add_sum_erase _ _ b,←add_sum_erase _ (request X) b,←add_assoc,←add_assoc,add_right_comm]
  refine Nat.add_le_add ?_ (sum_le_sum ?_)
  · have e := P.split x l u
    simp only [stock,count,if_neg (by omega : P.m+1 ≠ P.m), if_true,
      if_pos (by omega : P.m-1+1=P.m)]
    omega
  intro k v
  obtain ⟨d,r⟩ := mem_erase.mp v
  have q := (mem_erase.mp r).1
  rw [stock,count,if_neg (by omega : k+1 ≠ P.m),if_neg q]
  exact P.ordinary x l u k

def filled (X : ℕ) (tag : ℕ → ℕ) : Prop :=
  ∃ R, Layout (primes X) (depth X+1) (P.stock X) id (carry X) tag R

def tableAt (X : ℕ) :=
  if h : ∃ tag, P.filled X tag then h.choose else degree

variable {X : ℕ} {tag : ℕ → ℕ}

theorem feasible :
    ∀ᶠ X : ℕ in atTop, P.filled X (P.tableAt X) ∧
      ((edits X (P.tableAt X)).card:ℝ) ≤ Profile.budget X := by
  filter_upwards [expense,few (show (0:ℝ) < 1 by norm_num),P.fits] with X h e k
  rw [one_mul] at e
  have t := h.trans e
  rw [←Nat.cast_add] at t
  have s := (Nat.cast_le (α:=ℝ)).mp t
  have ok : ∃ tag, P.filled X tag := allocate _ _ _ _ _ (k.trans (by omega))
  have fit : P.filled X (P.tableAt X) := by
    rw [tableAt,dif_pos ok]
    exact ok.choose_spec
  refine ⟨fit,?_⟩
  obtain ⟨R,B⟩ := fit
  have y : edits X (P.tableAt X) ⊆ ((primes X) \ R) ∪ low X := by
    intro p r
    obtain ⟨o,d⟩ := mem_filter.mp r
    by_cases q : p ∈ R
    · refine mem_union_right _ (mem_filter.mpr ⟨o,?_⟩)
      by_contra! x
      exact d ((B.keep p q).trans (max_eq_right x))
    exact mem_union_left _ (mem_sdiff.mpr ⟨o,q⟩)
  have b := (card_le_card y).trans (card_union_le _ _)
  rw [card_sdiff_of_subset B.subset] at b
  refine le_trans ?_ h
  rw [← Nat.cast_add]
  apply Nat.cast_le.mpr
  have := B.size
  omega

theorem similar : near (P.tableAt) := by
  intro δ ε a b
  filter_upwards [P.feasible,negligible a b] with X e u
  intro f h
  exact (stability X _ _ h).trans ((mul_le_mul_of_nonneg_left e.2 (by norm_num : (0:ℝ) ≤ 2)).trans u)


theorem contents (h : P.filled X tag) {k : ℕ} (u : k ≤ depth X) :
    bin X tag k = P.stock X k := by
  obtain ⟨R,g⟩ := h
  let f (j : ℕ) := if j = k then (1:ℝ) else 0
  have t : (bin X tag k:ℝ) = ∑ p ∈ primes X, f (tag p) := by
    simp only [bin,f,←sum_boole]
  apply (Nat.cast_injective (R:=ℝ))
  rw [t,g.formula, sum_eq_zero (s:=R),add_zero]
  · simp [f,show k < depth X+1 by omega]
  intro p _
  simp [f,carry,show max (depth X+1) (degree p) ≠ k by omega]

end PlanAt

#print axioms PlanAt.fits
#print axioms PlanAt.feasible
#print axioms PlanAt.similar
#print axioms PlanAt.contents
end
end GapTwo.Cross
