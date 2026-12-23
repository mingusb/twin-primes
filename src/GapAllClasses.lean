import GapClasses

/-! Simultaneous, finite-window version. Each distinct residue has
to be represented by a distinct actual gap start, so at least p-2
starts are required. This holds for every fixed p, eventually in x. -/
namespace PrimeWindows.Gap.Progression
open Finset Classical
noncomputable section

def permitted (p : ℕ) := (range p).filter fun a => (¬p ∣ a) ∧ ¬p ∣ a+156
def starts (m x : ℕ) := (Ioc x (2*x)).filter fun n =>
  interval m x n ∧ Consecutive n (n+156)

theorem missing_at_most_two (p : ℕ) : p ≤ (permitted p).card+2 := by
  let s := (range p).filter fun i => p ∣ i+156
  have one : s.card ≤ 1 := by
    apply card_le_one.mpr
    intro a ha b hb
    obtain ⟨m,u⟩ := mem_filter.mp ha
    obtain ⟨n,v⟩ := mem_filter.mp hb
    have e : a % p = b % p :=
      Nat.ModEq.add_right_cancel' 156 (u.modEq_zero_nat.trans v.modEq_zero_nat.symm)
    rwa [Nat.mod_eq_of_lt (mem_range.mp m),Nat.mod_eq_of_lt (mem_range.mp n)] at e
  have sub : range p ⊆ permitted p ∪ s ∪ {0} := by
    intro i hi
    by_cases b : p ∣ i
    · have e := (Nat.mod_eq_of_lt (mem_range.mp hi)).symm.trans (Nat.mod_eq_zero_of_dvd b)
      exact mem_union_right _ (mem_singleton.mpr e)
    apply mem_union_left
    by_cases m : p ∣ i+156
    · exact mem_union_right _ (mem_filter.mpr ⟨hi,m⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨hi,b,m⟩)
  have bound := (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))
  rw [card_range,card_singleton] at bound
  omega

theorem at_once {m : ℕ} (hm : 0 < m) (p : ℕ) (A : Finset ℕ)
    (less : ∀ a ∈ A, a < p) (many : ∀ a ∈ A, Frequent m p a) :
    ∃ k, ∀ x ≥ k, A ⊆ (starts m x).image (fun n => n%p) := by
  induction A using Finset.induction_on with
  | empty => exact ⟨0,fun _ _ => empty_subset _⟩
  | @insert a A _ ih =>
    obtain ⟨b,h⟩ := many a (mem_insert_self a A)
    obtain ⟨c,g⟩ := ih (fun u v => less u (mem_insert_of_mem v)) (fun u v => many u (mem_insert_of_mem v))
    refine ⟨max b c, fun x hx t ht => ?_⟩
    rcases mem_insert.mp ht with e|e
    · subst t
      obtain ⟨n,hn,w,q⟩ := h x (by omega)
      have low := hn.1
      have high := (Nat.le_mul_of_pos_left (n-x) hm).trans_lt hn.2
      apply mem_image.mpr
      refine ⟨n,mem_filter.mpr ⟨mem_Ioc.mpr ⟨low,by omega⟩,hn,q⟩,?_⟩
      exact (show n%p = a%p from w).trans (Nat.mod_eq_of_lt (less a (mem_insert_self a A)))
    exact g x (by omega) e

theorem all_classes (src : LocalScores) (no : ¬ RecursWithin 154)
    {p m : ℕ} (hp : p.Prime) (big : 73 ≤ p) (hm : 0 < m) :
    ∃ k, ∀ x ≥ k, permitted p ⊆ (starts m x).image (fun n => n%p) ∧
      p ≤ (starts m x).card+2 := by
  obtain ⟨k,g⟩ := at_once hm p (permitted p)
    (fun _ h => mem_range.mp (mem_filter.mp h).1) (fun a h => by
    obtain ⟨_,l,u⟩ := mem_filter.mp h
    exact every_class src no hp big l u hm)
  exact ⟨k,fun x hx => ⟨g x hx,(missing_at_most_two p).trans
    (Nat.add_le_add_right ((card_le_card (g x hx)).trans card_image_le) 2)⟩⟩

theorem seventy_one (src : LocalScores) (no : ¬ RecursWithin 154)
    {m : ℕ} (hm : 0 < m) :
    (permitted 73).card = 71 ∧ ∃ k, ∀ x ≥ k, 71 ≤ (starts m x).card := by
  obtain ⟨k,b⟩ := all_classes src no (by decide : Nat.Prime 73) le_rfl hm
  exact ⟨by decide +kernel,k,fun x hx => by have := (b x hx).2; omega⟩

#print axioms missing_at_most_two
#print axioms at_once
#print axioms all_classes
#print axioms seventy_one

end
end PrimeWindows.Gap.Progression
