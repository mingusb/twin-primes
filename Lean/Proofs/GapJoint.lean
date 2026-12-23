module
public import GapIntervals
public import GapClassMass
public import Mathlib.Data.Finset.Sum

@[expose] public section


/-! Count distinct obligations in one actual interval. A gap of 156
is indexed by its starting class. Every other gap is indexed by its
length, so one observed pair cannot discharge two obligations. -/
namespace PrimeWindows.Gap.Progression
open Finset Classical
noncomputable section

open Multi SieveKit ShiftTransfer ShiftTest Benchmark

abbrev Label := ℕ ⊕ ℕ

def label (p : ℕ) (z : Event) : Label :=
  if z.2 = 156 then .inl (z.1%p) else .inr z.2

def inWindow (m x D : ℕ) :=
  (events x (Icc 156 D)).filter fun z => interval m x z.1

def demand (p D : ℕ) := (permitted p).card + requiredSizes D - 1

theorem joint_subset {m x p D : ℕ} (pos : 0 < m) (high : 156 ≤ D)
    (all : permitted p ⊆ (starts m x).image (fun n => n%p)) :
    (permitted p).disjSum ((seen m x D).erase 156) ⊆
      (inWindow m x D).image (label p) := by
  intro u hu
  rcases mem_disjSum.mp hu with ⟨a,ma,rfl⟩|⟨d,md,rfl⟩
  · obtain ⟨n,hn,eq⟩ := mem_image.mp (all ma)
    obtain ⟨l,w,g⟩ := mem_filter.mp hn
    exact mem_image.mpr ⟨(n,156),mem_filter.mpr ⟨mem_filter.mpr
      ⟨mem_product.mpr ⟨l,mem_Icc.mpr ⟨le_rfl,high⟩⟩,g⟩,w⟩,by simp [label,eq]⟩
  obtain ⟨ne,h⟩ := mem_erase.mp md
  obtain ⟨r,n,w,g⟩ := mem_filter.mp h
  have lo := w.1
  have hi := (Nat.le_mul_of_pos_left _ pos).trans_lt w.2
  have nb : n ∈ band x := mem_Ioc.mpr ⟨lo,by omega⟩
  exact mem_image.mpr ⟨(n,d),mem_filter.mpr ⟨mem_filter.mpr
    ⟨mem_product.mpr ⟨nb,r⟩,g⟩,w⟩,by simp [label,ne]⟩

theorem jointly (src : LocalScores) (no : ¬ RecursWithin 154)
    {m p D : ℕ} (pos : 0 < m) (hp : p.Prime) (big : 73 ≤ p) (le : 208 ≤ D) :
    ∃ k, ∀ x ≥ k, demand p D ≤ ((inWindow m x D).image (label p)).card := by
  obtain ⟨a,ha⟩ := all_classes src no hp big pos
  obtain ⟨b,hb⟩ := see_all src no pos le
  refine ⟨max a b,fun x hx => ?_⟩
  have sub := joint_subset pos (by omega : 156 ≤ D) (ha x (by omega)).1
  have count := card_le_card sub
  rw [card_disjSum] at count
  have loss := card_le_card (show seen m x D ⊆ insert 156 ((seen m x D).erase 156) by
    intro z h
    by_cases hz : z = 156
    · exact mem_insert.mpr (.inl hz)
    exact mem_insert.mpr (.inr (mem_erase.mpr ⟨hz,h⟩)))
  have drop := loss.trans (card_insert_le ..)
  have many := hb x (by omega)
  unfold demand
  omega

theorem joint_million (src : LocalScores) (no : ¬ RecursWithin 154) :
    ∃ k, ∀ x ≥ k, 6484 ≤ (inWindow 100 x 1000000).card := by
  obtain ⟨k,h⟩ := jointly src no (by decide : 0 < 100)
    (by decide : Nat.Prime 73) le_rfl (by decide : 208 ≤ 1000000)
  exact ⟨k,fun x hx => le_trans (by decide +kernel : 6484 ≤ demand 73 1000000)
    ((h x hx).trans card_image_le)⟩

theorem required_misses (src : LocalScores) (no : ¬ RecursWithin 154)
    {p D : ℕ} (hp : p.Prime) (big : 73 ≤ p) (le : 208 ≤ D) :
    ∃ k, ∀ x ≥ k, demand p D ≤ (misses D x).card := by
  obtain ⟨k,h⟩ := jointly src no (by decide : 0 < 1) hp big le
  refine ⟨k,fun x hx => ?_⟩
  apply le_trans ((h x hx).trans card_image_le)
  apply le_trans (card_le_card (filter_subset _ _))
  exact starts_once (fun d hd => lt_of_lt_of_le (by decide : 2 < 156) (mem_Icc.mp hd).1)
    (fun _ hd => (mem_Icc.mp hd).2)

#print axioms jointly
#print axioms joint_million
#print axioms required_misses


end
end PrimeWindows.Gap.Progression
