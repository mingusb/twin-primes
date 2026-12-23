module
public import GapTailProduct
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section


/-! A fixed finite set of prescribed residues costs a constant in the
density of allowed shifts. At the later primes only the number of
excluded remainders matters. -/
namespace PrimeWindows.Gap.Bare
open Finset Classical Progression
noncomputable section

def choices (H : Finset ℕ) (p : ℕ) :=
  (range p).filter fun a => good H p a

theorem choices_nn {H : Finset ℕ} (adm : Admissible H) {p : ℕ} (pr : p.Prime) :
    0 < (choices H p).card := by
  obtain ⟨a,m⟩ := choose_start adm pr
  apply card_pos.mpr
  refine ⟨a%p,mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ pr.pos),?_⟩⟩
  intro i h d
  apply m i h
  have e : a ≡ a%p [MOD p] := (Nat.mod_mod _ _).symm
  exact Nat.modEq_zero_iff_dvd.mp ((e.add_right _).trans d.modEq_zero_nat)

theorem choices_count (H : Finset ℕ) {p : ℕ} (hp : p.Prime) :
    p ≤ (choices H p).card + H.card := by
  let f := fun h : ℕ => (p-h%p)%p
  have sub : range p ⊆ choices H p ∪ H.image f := by
    intro a ha
    by_cases ok : good H p a
    · exact mem_union_left _ (mem_filter.mpr ⟨ha,ok⟩)
    unfold good at ok
    push Not at ok
    obtain ⟨h,m,d⟩ := ok
    have l := Nat.mod_lt h hp.pos
    have eq : p-h%p+h ≡ p [MOD p] := by
      have e : h ≡ h%p [MOD p] := (Nat.mod_mod _ _).symm
      exact (e.add_left _).trans (by rw [Nat.sub_add_cancel l.le])
    have v : p-h%p+h ≡ a+h [MOD p] :=
      eq.trans (Nat.modulus_modEq_zero.trans d.modEq_zero_nat.symm)
    have res : (p-h%p)%p = a%p := Nat.ModEq.add_right_cancel' h v
    exact mem_union_right _ (mem_image.mpr ⟨h,m,res.trans (Nat.mod_eq_of_lt (mem_range.mp ha))⟩)
  have a := (card_le_card sub).trans (card_union_le ..)
  rw [card_range] at a
  exact a.trans (Nat.add_le_add_left card_image_le _)

def shifts (P : Finset ℕ) (A : ℕ → Finset ℕ) :=
  (range (∏ p ∈ P, p)).filter fun n => ∀ p ∈ P, n%p ∈ A p

theorem independent_choices {P : Finset ℕ} (pr : ∀ p ∈ P, Nat.Prime p)
    {A : ℕ → Finset ℕ} (inside : ∀ p ∈ P, A p ⊆ range p) :
    (∏ p ∈ P, (A p).card) ≤ (shifts P A).card := by
  let v := fun (n p : ℕ) (_ : p ∈ P) => n%p
  have sub : P.pi A ⊆ (shifts P A).image v := by
    intro f hf
    let b := fun p => if m : p ∈ P then f p m else 0
    obtain ⟨c,hc,eq⟩ := simultaneous b P pr
    have values (p : ℕ) (mp : p ∈ P) : c%p = f p mp := by
      have h : c%p = b p%p := eq p mp
      rw [h,show b p = f p mp by simp [b,mp]]
      exact Nat.mod_eq_of_lt (mem_range.mp (inside p mp (mem_pi.mp hf p mp)))
    exact mem_image.mpr ⟨c,mem_filter.mpr ⟨mem_range.mpr hc,fun p m =>
      (values p m).symm ▸ mem_pi.mp hf p m⟩,funext fun p => funext fun m => values p m⟩
  rw [←Finset.card_pi]
  exact (card_le_card sub).trans card_image_le

#print axioms choices_count
#print axioms independent_choices
end
end PrimeWindows.Gap.Bare
