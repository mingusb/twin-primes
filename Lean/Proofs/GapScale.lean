module
public import GapDelta

@[expose] public section


/-! Use the same extraction certificate for all scales divisible
by a prescribed primorial, for any gap statistic hitting 34-tuples. -/
namespace PrimeWindows.Gap.Extract
open Finset
open Classical Progression
noncomputable section

def Captures (E : ℕ → Prop) :=
  ∀ H : Finset ℕ, H.card = 34 → Admissible H → Meets E H

theorem ordinary_capture (src : DHL 34) : Captures Smooth.Pair :=
  fun H c a => difference_of_twice (src H c a)

theorem affine {S : Finset ℕ} {q b : ℕ} (ok : ∀ p : ℕ, p.Prime → p ∣ q ∨ misses S p) :
    Admissible (S.image (fun x => q*x+b)) := by
  intro p pr
  rcases ok p pr with dv|miss
  · have : ((S.image (fun x => q*x+b)).image (· % p)) ⊆ {b%p} := by
      intro y hy
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      obtain ⟨x,_,rfl⟩ := mem_image.mp hx
      rw [mem_singleton,Nat.add_mod,Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left dv x),zero_add,
        Nat.mod_mod]
    by_contra! fail
    have f : range p ⊆ ({b%p} : Finset ℕ) := by
      intro r hr
      obtain ⟨x,hx,v⟩ := fail r (mem_range.mp hr)
      exact this (mem_image.mpr ⟨x,hx,v⟩)
    have w := card_le_card f
    rw [card_range,card_singleton] at w
    exact pr.one_lt.not_ge w
  obtain ⟨r,hr,l⟩ := miss
  by_contra! fail
  have f : range p ⊆ ((range p).erase r).image (fun z => (q*z+b)%p) := by
    intro t ht
    obtain ⟨x,hx,v⟩ := fail t (mem_range.mp ht)
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    refine mem_image.mpr ⟨z%p,mem_erase.mpr ⟨l z hz,mem_range.mpr (Nat.mod_lt _ pr.pos)⟩,?_⟩
    rw [← v,Nat.add_mod,Nat.mul_mod,Nat.mod_mod,← Nat.mul_mod,← Nat.add_mod]
  have w := (card_le_card f).trans card_image_le
  rw [card_erase_of_mem (mem_range.mpr hr),card_range] at w
  have := pr.pos
  omega

theorem scale {E : ℕ → Prop} {n q : ℕ} {P : Finset ℕ} (src : Captures E)
    (pos : 0 < q) (w : Wins 34 P n)
    (all : ∀ p ∈ range 35, Nat.Prime p → p ∣ q ∨ p ∈ P) :
    Star (fun x => E (q*x)) n := by
  intro S hs
  obtain ⟨H,sub,c,hp⟩ := w S hs
  have ok : ∀ p : ℕ, p.Prime → p ∣ q ∨ misses H p := by
    intro p pr
    by_cases b : p < 35
    · exact (all p (mem_range.mpr b) pr).imp_right (hp p)
    exact Or.inr (misses_large (by omega))
  have size : (H.image (fun x => q*x+0)).card = 34 := by
    rw [card_image_of_injective _ (by
      intro a b e
      simpa using Nat.eq_of_mul_eq_mul_left pos (Nat.add_right_cancel e)),c]
  obtain ⟨x,hx,y,hy,l,r⟩ := src _ size (affine ok)
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
  simp only [add_zero] at l r
  exact ⟨i,sub hi,j,sub hj,lt_of_mul_lt_mul_left l (Nat.zero_le _),by simpa only [Nat.mul_sub] using r⟩

theorem even {E : ℕ → Prop} (src : Captures E) :
    Star (fun x => E (2*x)) 91 :=
  scale src (by decide) Sites34.node2046 (by decide +kernel)

theorem six {E : ℕ → Prop} (src : Captures E) :
    Star (fun x => E (6*x)) 61 :=
  scale src (by decide) Sites34.node2044 (by decide +kernel)

theorem many_multiples {E : ℕ → Prop} (src : Captures E) (L : ℕ) :
    L/180 ≤ Tally E 0 L ∧ L/90 ≤ Tally (fun x => E (2*x)) 0 L ∧
    L/60 ≤ Tally (fun x => E (6*x)) 0 L :=
  ⟨lower_count (transfer src) L, lower_count (even src) L, lower_count (six src) L⟩

#print axioms many_multiples

end

end PrimeWindows.Gap.Extract
