import MultiStock

namespace GapTwo.Multi
open Strip Strip.Survivor Finset Filter Real Classical
open GapTwo.Chen hiding charge depth
open GapTwo.Lift hiding charge depth target
open GapTwo.Moments
open GapTwo.Profile
open ArithmeticFunction hiding log
open scoped Topology
open GapTwo.Paired
open GapTwo.Composite
noncomputable section

def filled (X : ℕ) (a b : ℝ) (tag : ℕ → ℕ) : Prop :=
  ∃ R, Layout (primes X) (depth X+1) (stock X a b) id (carry X) tag R

def tableAt (a b : ℝ) (X : ℕ) :=
  if h : ∃ tag, filled X a b tag then h.choose else degree

variable {X : ℕ} {a b : ℝ} {tag : ℕ → ℕ}

theorem feasible (p₀ : 0 ≤ a) (p₁ : 0 ≤ b) :
    ∀ᶠ X : ℕ in atTop, filled X a b (tableAt a b X) ∧
      ((edits X (tableAt a b X)).card:ℝ) ≤ Profile.budget X := by
  filter_upwards [expense,few (show (0:ℝ) < 1 by norm_num),stock_fits p₀ p₁] with X h e k
  rw [one_mul] at e
  have t := h.trans e
  rw [←Nat.cast_add] at t
  have s := (Nat.cast_le (α:=ℝ)).mp t
  have ok : ∃ tag, filled X a b tag := allocate _ _ _ _ _ (k.trans (by omega))
  have fit : filled X a b (tableAt a b X) := by
    rw [tableAt,dif_pos ok]
    exact ok.choose_spec
  refine ⟨fit,?_⟩
  obtain ⟨R,B⟩ := fit
  have y : edits X (tableAt a b X) ⊆ ((primes X) \ R) ∪ low X := by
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

theorem similar (p₀ : 0 ≤ a) (p₁ : 0 ≤ b) : near (tableAt a b) := by
  intro δ ε a b
  filter_upwards [feasible p₀ p₁,negligible a b] with X e u
  intro f h
  exact (stability X _ _ h).trans ((mul_le_mul_of_nonneg_left e.2 (by norm_num : (0:ℝ) ≤ 2)).trans u)


theorem contents (h : filled X a b tag) {k : ℕ} (u : k ≤ depth X) :
    bin X tag k = stock X a b k := by
  obtain ⟨R,g⟩ := h
  let f (j : ℕ) := if j = k then (1:ℝ) else 0
  have t : (bin X tag k:ℝ) = ∑ p ∈ primes X, f (tag p) := by
    simp only [bin,f,←sum_boole]
  apply (Nat.cast_injective (R:=ℝ))
  rw [t,g.formula, sum_eq_zero (s:=R),add_zero]
  · simp [f,show k < depth X+1 by omega]
  intro p _
  simp [f,carry,show max (depth X+1) (degree p) ≠ k by omega]

theorem two_base (p : 0 ≤ a) (q : 0 ≤ b) :
    baseCheck (tableAt a b) (a+b) := by
  filter_upwards [feasible p q,goes.eventually (eventually_ge_atTop 1)] with X u v
  rw [contents u.1 (Nat.zero_le _),contents u.1 v,stock,stock,add_mul]
  rw [whole,rounded,Nat.cast_add,Nat.cast_one]
  linarith only [Nat.lt_floor_add_one (a*forecast X),Nat.le_ceil (b*forecast X)]

theorem next_pair (h : filled X a b tag) {k : ℕ} (u : k < depth X) (e : 0 < k) :
    Profile.target X k ≤ (bin X tag k:ℝ) + bin X tag (k+1) := by
  refine (Nat.le_ceil _).trans ?_
  rw [←Nat.cast_add]
  apply Nat.cast_le.mpr
  change request X k ≤ _
  rw [contents h (show k+1 ≤ depth X from u)]
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero e.ne'
  rw [stock,trimmed]
  split
  next j =>
    obtain rfl : i = 1 := by omega
    rw [contents h (by omega : 1+1 ≤ depth X),stock,trimmed,if_neg (by decide)]
    change request X 2 ≤ request X 1 + (request X 2 - request X 1)
    omega
  next => exact Nat.le_add_left _ _

theorem adjacent (p : 0 ≤ a) (q : 0 ≤ b) : supply (tableAt a b) := by
  intro k t c l
  filter_upwards [feasible p q,goes.eventually (eventually_gt_atTop k),
    Drift.scale_limit.eventually (eventually_gt_atTop 0),eventually_gt_atTop 1] with X v g w j
  refine le_trans ?_ (next_pair v.1 g t)
  have r := Moving.positive j
  unfold Profile.target
  gcongr

#print axioms feasible
#print axioms similar
#print axioms contents
#print axioms two_base
#print axioms next_pair
#print axioms adjacent
end
end GapTwo.Multi
