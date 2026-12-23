import PairedQuota

namespace GapTwo.Paired
open Strip Strip.Survivor Finset Filter Real Classical
open GapTwo.Chen hiding charge depth
open GapTwo.Lift hiding charge depth target
open GapTwo.Moments
open GapTwo.Profile
open ArithmeticFunction hiding log
open scoped Topology
noncomputable section

structure Plan (m : ℕ) (z C : ℝ) : Prop where
  pos : 0 < m
  slope : 0 < z
  cap : z ≤ 0.34325
  slack : 0 ≤ C

def placed (m X : ℕ) (z C : ℝ) (tag : ℕ → ℕ) : Prop :=
  ∃ R, Layout (primes X) (depth X) (pieces m X z C) Nat.succ (carry X) tag R

def model (m : ℕ) (z C : ℝ) (X : ℕ) :=
  if h : ∃ tag, placed m X z C tag then h.choose else degree

variable {m X : ℕ} {z C : ℝ} {tag : ℕ → ℕ}

theorem valid (g : Plan m z C) :
    ∀ᶠ X : ℕ in atTop, placed m X z C (model m z C X) ∧
      ((edits X (model m z C X)).card:ℝ) ≤ Profile.budget X := by
  filter_upwards [expense,few (show (0:ℝ) < 1 by norm_num),fits m g.slope g.cap g.slack,
    goes.eventually (eventually_gt_atTop m)] with X h e u w
  rw [one_mul] at e
  have t := h.trans e
  rw [←Nat.cast_add] at t
  have s := (Nat.cast_le (α:=ℝ)).mp t
  have k := total w g.pos u
  have a : ∃ tag, placed m X z C tag := allocate _ _ _ _ _ (k.trans (by omega))
  have b : placed m X z C (model m z C X) := by
    rw [model,dif_pos a]
    exact a.choose_spec
  refine ⟨b,?_⟩
  obtain ⟨R,B⟩ := b
  have y : edits X (model m z C X) ⊆ ((primes X) \ R) ∪ low X := by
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

theorem close_model (g : Plan m z C) : near (model m z C) := by
  intro δ ε a b
  filter_upwards [valid g,negligible a b] with X e u
  intro f h
  exact (stability X _ _ h).trans ((mul_le_mul_of_nonneg_left e.2 (by norm_num : (0:ℝ) ≤ 2)).trans u)

theorem placed_bin (h : placed m X z C tag) {k : ℕ} (u : k < depth X) :
    bin X tag (k+1) = pieces m X z C k := by
  obtain ⟨R,g⟩ := h
  let f (j : ℕ) := if j = k+1 then (1:ℝ) else 0
  have t : (bin X tag (k+1):ℝ) = ∑ p ∈ primes X, f (tag p) := by
    simp only [bin,f,←sum_boole]
  apply (Nat.cast_injective (R:=ℝ))
  rw [t,g.formula, sum_eq_zero (s:=R),add_zero]
  · simp [f,mem_range.mpr u]
  intro p _
  simp [f,carry,show max (depth X+1) (degree p) ≠ k+1 by omega]

theorem empty_zero (h : placed m X z C tag) : bin X tag 0 = 0 := by
  obtain ⟨R,w⟩ := h
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro p u
  obtain ⟨pS,r⟩ := mem_filter.mp u
  rcases w.labels p pS with b|⟨i,_,b⟩
  · unfold carry at b;omega
  · omega

#print axioms valid
#print axioms close_model
#print axioms placed_bin
#print axioms empty_zero
end
end GapTwo.Paired
