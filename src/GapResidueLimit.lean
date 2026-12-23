import GapFriable31

/-! A residue deficit forces exceptions. At the prime 31 a 34-position
admissible pattern needs at least four exceptional pairs for cutoff 29. -/
namespace PrimeWindows.Gap.Progression.Smooth
open Finset Classical
noncomputable section

def repeats (H : Finset ℕ) (p : ℕ) :=
  H.filter fun y => ∃ x ∈ H, x < y ∧ p ∣ y-x

theorem repeated_marks (H : Finset ℕ) (a : Admissible H) {p : ℕ} (pr : p.Prime) :
    H.card + 1 ≤ (repeats H p).card + p := by
  obtain ⟨r,b,miss⟩ := a p pr
  let U := H \ repeats H p
  have incl : U.image (· % p) ⊆ (range p).erase r := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact mem_erase.mpr ⟨miss x (mem_sdiff.mp hx).1,mem_range.mpr (Nat.mod_lt _ pr.pos)⟩
  have part {x y : ℕ} (hx : x ∈ U) (hy : y ∈ U) (l : x < y) (c : x%p = y%p) : False := by
    have h := mem_sdiff.mp hy
    exact h.2 (mem_filter.mpr ⟨h.1,x,(mem_sdiff.mp hx).1,l,(Nat.modEq_iff_dvd' l.le).mp c⟩)
  have inj : Set.InjOn (· % p) (↑U : Set ℕ) := by
    intro x hx y hy c
    rcases lt_trichotomy x y with lt|eq|gt
    · exact (part hx hy lt c).elim
    · exact eq
    · exact (part hy hx gt c.symm).elim
  have v := card_le_card incl
  rw [card_image_of_injOn inj,card_erase_of_mem (mem_range.mpr b),card_range] at v
  have w : U.card = H.card - (repeats H p).card :=
    card_sdiff_of_subset (filter_subset _ _)
  omega

def Restricted (k b : ℕ) : Prop :=
  ∃ H : Finset ℕ, H.card = k ∧ Admissible H ∧
    ∀ x ∈ H, ∀ y ∈ H, x < y → Regular b (y-x)

theorem cutoff_min {k b p : ℕ} (ok : Restricted k b) (pr : p.Prime) (small : p ≤ k) :
    p ≤ b := by
  obtain ⟨H,h,a,e⟩ := ok
  have v := repeated_marks H a pr
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (repeats H p).card by omega)
  obtain ⟨m,x,l,lt,dv⟩ := mem_filter.mp hy
  exact (e x l y m lt).2 p pr dv

theorem sharp_cutoff (b : ℕ) : Restricted 34 b ↔ 31 ≤ b := by
  constructor
  · intro h
    exact cutoff_min h (by decide : Nat.Prime 31) (by decide)
  intro h
  refine ⟨set31,marks31.size,marks31.misses,fun x hx y hy lt => ?_⟩
  have s := (condition marks31 hx hy lt).2
  exact ⟨s.1,fun p hp dv => (s.2 p hp dv).trans h⟩

theorem minimum_four {H : Finset ℕ} (h : H.card = 34) (a : Admissible H) :
    4 ≤ (repeats H 31).card := by
  have v := repeated_marks H a (by decide : Nat.Prime 31)
  omega

#print axioms repeated_marks
#print axioms sharp_cutoff
#print axioms minimum_four

end
end PrimeWindows.Gap.Progression.Smooth
