import ProfileTail

namespace GapTwo.Profile
open Strip Strip.Survivor Finset Filter Real Classical
open GapTwo.Chen GapTwo.Moments GapTwo.Lift
open ArithmeticFunction hiding log
open scoped Topology
noncomputable section

/-- In the pair with index m+2 the earlier column already
contains request X (m+1) entries. Use that credit exactly once. -/
def trimmed (X m k : ℕ) :=
  if k = m+2 then request X k - request X (m+1) else request X k

theorem smaller (X m k : ℕ) : trimmed X m k ≤ request X k := by
  unfold trimmed
  split <;> omega

def reduced (X m : ℕ) (tag : ℕ → ℕ) :=
  ∃ R, Layout (primes X) (depth X) (trimmed X m) (assign m) (carry X) tag R

theorem possible (m : ℕ) : ∀ᶠ X : ℕ in atTop, ∃ tag, reduced X m tag := by
  filter_upwards [expense,few (show (0:ℝ) < 1 by norm_num)] with X h e
  rw [one_mul] at e
  have w := h.trans e
  rw [←Nat.cast_add] at w
  have s := (Nat.cast_le (α:=ℝ)).mp w
  have v : ∑ k ∈ range (depth X), trimmed X m k ≤ (primes X).card :=
    (sum_le_sum (fun k _ => smaller X m k)).trans (by omega)
  obtain ⟨tag,R,g⟩ := allocate _ _ _ (assign m) (carry X) v
  exact ⟨tag,R,g⟩

def witness (X m : ℕ) := if h : ∃ tag, reduced X m tag then h.choose else degree

theorem trimmed_valid (m : ℕ) : ∀ᶠ X : ℕ in atTop, reduced X m (witness X m) := by
  filter_upwards [possible m] with X h
  rw [witness,dif_pos h]
  exact h.choose_spec

theorem trimmed_cheap (m : ℕ) : ∀ᶠ X : ℕ in atTop, ((edits X (witness X m)).card:ℝ) ≤ budget X := by
  filter_upwards [expense,trimmed_valid m] with X h v
  obtain ⟨R,e⟩ := v
  have w : edits X (witness X m) ⊆ ((primes X) \ R) ∪ low X := by
    intro p t
    obtain ⟨a,b⟩ := mem_filter.mp t
    by_cases q : p ∈ R
    · refine mem_union_right _ (mem_filter.mpr ⟨a,?_⟩)
      by_contra! u
      exact b ((e.keep p q).trans (max_eq_right u))
    exact mem_union_left _ (mem_sdiff.mpr ⟨a,q⟩)
  have b := (card_le_card w).trans (card_union_le _ _)
  rw [card_sdiff_of_subset e.subset] at b
  refine le_trans ?_ h
  rw [← Nat.cast_add]
  apply Nat.cast_le.mpr
  have := e.size
  have q : ∑ k ∈ range (depth X), trimmed X m k ≤ ∑ k ∈ range (depth X), request X k :=
    sum_le_sum (fun k _ => smaller X m k)
  omega

theorem close (m : ℕ) : near (fun X => witness X m) := by
  intro δ ε a b
  filter_upwards [trimmed_cheap m,negligible a b] with X e u
  intro f h
  exact (stability X _ _ h).trans ((mul_le_mul_of_nonneg_left e (by norm_num : (0:ℝ) ≤ 2)).trans u)

#print axioms possible
#print axioms trimmed_valid
#print axioms trimmed_cheap
#print axioms close
end
end GapTwo.Profile
