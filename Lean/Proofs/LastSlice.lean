module
public import LastPick
public import Mathlib.Combinatorics.Additive.CauchyDavenport

@[expose] public section


namespace PrimeWindows.Gap.Extract.Modular
open Finset Progression Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 2800

namespace Last

open scoped Pointwise
def slice (A : Finset ℕ) (r : Z) : Finset ℤ :=
  (A.filter fun i : ℕ => (i:Z)=r).image Nat.cast

theorem size (A : Finset ℕ) (r : Z) : (slice A r).card = mass A r :=
  card_image_of_injective _ Nat.cast_injective

theorem lift {C D : Finset ℕ} (z : 0 ∈ D)
    (p : ∀ i ∈ C, ∀ j ∈ C, i < j → j-i ∈ D)
    {i j : ℕ} (a : i ∈ C) (b : j ∈ C) (v : j ≤ i) :
    (i:ℤ)-j ∈ slice D ((i:Z)-j) := by
  have e : i-j ∈ D := by
    rcases v.eq_or_lt with rfl|q
    · simpa using z
    exact p _ b _ a q
  exact mem_image.mpr ⟨i-j,mem_filter.mpr ⟨e,Nat.cast_sub v⟩,Nat.cast_sub v⟩

/-- Keep both possible orders. For two occupied residue classes, the
distinct signed differences number at least the sum of their sizes minus one. -/
theorem adjacent {C D : Finset ℕ} (z : 0 ∈ D)
    (p : ∀ i ∈ C, ∀ j ∈ C, i < j → j-i ∈ D)
    {r s : Z} (u : 0 < mass C r) (v : 0 < mass C s) :
    mass C r + mass C s ≤ mass D (r-s) + mass D (s-r) + 1 := by
  have a : (slice C r).Nonempty := card_pos.mp (by rw [size];exact u)
  have b : (-(slice C s)).Nonempty := card_pos.mp (by rw [card_neg,size];exact v)
  have low := cauchy_davenport_of_isAddTorsionFree a b
  rw [card_neg,size,size,← sub_eq_add_neg] at low
  have inside : slice C r - slice C s ⊆ slice D (r-s) ∪ -slice D (s-r) := by
    intro d hd
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_sub.mp hd
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    obtain ⟨ci,rfl⟩ := mem_filter.mp hi
    obtain ⟨cj,rfl⟩ := mem_filter.mp hj
    apply mem_union.mpr
    rcases le_total j i with h|h
    · exact Or.inl (lift z p ci cj h)
    exact Or.inr (by simpa using lift z p cj ci h)
  have up := (card_le_card inside).trans (card_union_le _ _)
  rw [card_neg,size,size] at up
  omega

theorem alone {C D : Finset ℕ} (z : 0 ∈ D)
    (p : ∀ i ∈ C, ∀ j ∈ C, i < j → j-i ∈ D) (r : Z) :
    mass C r ≤ mass D 0 := by
  by_cases h : 0 < mass C r
  · have m := adjacent z p h h
    rw [sub_self] at m
    omega
  omega

#print axioms adjacent

end Last

end
end PrimeWindows.Gap.Extract.Modular
