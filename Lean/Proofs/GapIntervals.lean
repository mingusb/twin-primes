module
public import GapObserved

@[expose] public section


/-! Require the sizes in every sufficiently late relative interval, not
only at a sequence of unspecified times. -/
namespace PrimeWindows.Gap.Progression
open Finset Classical
noncomputable section

theorem block_witness {x : ℕ} (pos : 0 < x) (even : x%2 = 0) :
    Witness (x+154) (Icc x (x+154)).toList := by
  obtain ⟨E,m,free⟩ := impossible_sound (x := x) guard_check
  obtain ⟨U,d,low,card,fits,ext⟩ := extensions E m
  have nz : x+d ∉ U := by
    intro h
    have l := fits _ h
    omega
  refine ⟨insert (x+d) U,by rw [card_insert_of_notMem nz,card],ext x even free,?_⟩
  intro i mi j mj jump
  have cond : x ≤ j-i ∧ j-i ≤ x+154 := by
    rcases mem_insert.mp mj with r|r
    · rcases mem_insert.mp mi with s|s
      · omega
      have l := fits _ s
      omega
    have l := fits _ r
    omega
  exact ⟨cond.2,mem_toList.mpr (mem_Icc.mpr cond)⟩

theorem see_next (src : LocalScores) (no : ¬RecursWithin 154)
    {m : ℕ} (pos : 0 < m) {b : ℕ} (even : b%2 = 0) :
    ∃ k, ∀ x ≥ k, (seen m x b).card < (seen m x (b+156)).card := by
  obtain ⟨k,h⟩ := see_row src no pos (block_witness (by omega : 0 < b+2) (by omega))
  refine ⟨k,fun x hx => ?_⟩
  obtain ⟨g,hg,m⟩ := h x hx
  have low := (mem_Icc.mp (mem_toList.mp hg)).1
  apply card_lt_card
  refine ⟨seen_mono _ _ (by omega), fun sub => ?_⟩
  rw [show b+2+154 = b+156 by omega] at m
  have u := (mem_Icc.mp (mem_filter.mp (sub m)).1).2
  omega

theorem see_more (src : LocalScores) (no : ¬RecursWithin 154)
    {m : ℕ} (pos : 0 < m) {b c : ℕ} (even : b%2 = 0)
    (seed : ∃ k, ∀ x ≥ k, c ≤ (seen m x b).card) (D : ℕ) (le : b ≤ D) :
    ∃ k, ∀ x ≥ k, c + (D-b)/156 ≤ (seen m x D).card := by
  have aux (i : ℕ) : ∃ k, ∀ x ≥ k, c+i ≤ (seen m x (b+156*i)).card := by
    induction i with
    | zero => simpa using seed
    | succ i ih =>
      obtain ⟨a,ha⟩ := ih
      obtain ⟨d,hd⟩ := see_next src no pos (by omega : (b+156*i)%2 = 0)
      refine ⟨max a d,fun x hx => ?_⟩
      have e := ha x (by omega)
      have j := hd x (by omega)
      rw [Nat.mul_succ,←Nat.add_assoc b]
      omega
  obtain ⟨k,h⟩ := aux ((D-b)/156)
  exact ⟨k,fun x hx => (h x hx).trans (card_le_card (seen_mono _ _ (by omega)))⟩

def requiredSizes (D : ℕ) := 6 + (D-208)/156

theorem see_all (src : LocalScores) (no : ¬RecursWithin 154)
    {m D : ℕ} (pos : 0 < m) (le : 208 ≤ D) :
    ∃ k, ∀ x ≥ k, requiredSizes D ≤ (seen m x D).card :=
  see_more src no pos (by decide : 208%2 = 0) (see_six src no pos) D le

#print axioms block_witness
#print axioms see_all


end
end PrimeWindows.Gap.Progression
