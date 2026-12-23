module
public import TriadMirror

@[expose] public section


namespace PrimeWindows.Gap.Extract.Modular.Triad
open Finset Classical
noncomputable section
set_option maxHeartbeats 1000000

def part (S : Finset ℕ) (r : Z3) := S.filter fun x : ℕ => (x:Z3) = r

theorem mem_part {S : Finset ℕ} {r : Z3} {x : ℕ} :
    x ∈ part S r ↔ x ∈ S ∧ (x:Z3) = r := mem_filter

theorem part_le (S : Finset ℕ) (r : Z3) : part S r ⊆ S := filter_subset ..

theorem plenty (n : ℕ) (r : Z3) : n ≤ (part (range (3*n)) r).card := by
  have t : (range n).image (fun i => 3*i+r.val) ⊆ part (range (3*n)) r := by
    intro k hk
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hk
    have w : r.val < 3 := r.val_lt
    have e := mem_range.mp hi
    refine mem_part.mpr ⟨mem_range.mpr (by omega),?_⟩
    rw [Nat.cast_add,Nat.cast_mul,ZMod.natCast_self,zero_mul,zero_add,ZMod.natCast_zmod_val]
  have k := card_le_card t
  rw [card_image_of_injective _ (fun i j h => by change 3*i+r.val = 3*j+r.val at h;omega),
    card_range] at k
  exact k

theorem apart {S : Finset ℕ} {r s : Z3} (ne : r ≠ s) :
    Disjoint (part S r) (part S s) := by
  exact disjoint_left.mpr fun _ a b =>
    ne ((mem_part.mp a).2.symm.trans (mem_part.mp b).2)

theorem pair_split {A I : Finset ℕ} {r : Z3}
    (s : A ⊆ part I 0 ∪ part I r) :
    A = part A 0 ∪ part A r := by
  refine Subset.antisymm ?_ (union_subset (part_le ..) (part_le ..))
  intro x hx
  rcases mem_union.mp (s hx) with a|a
  · exact mem_union_left _ (mem_part.mpr ⟨hx,(mem_part.mp a).2⟩)
  · exact mem_union_right _ (mem_part.mpr ⟨hx,(mem_part.mp a).2⟩)

theorem split_cover {A I D : Finset ℕ} {r : Z3}
    (s : A ⊆ part I 0 ∪ part I r) (t : Z3) (v : part I t ⊆ sums A D) :
    part I t ⊆ sums (part A 0) (part D t) ∪ sums (part A r) (part D (t-r)) := by
  intro x hx
  obtain ⟨⟨b,d⟩,m,rfl⟩ := mem_image.mp (v hx)
  obtain ⟨hb,hd⟩ := mem_product.mp m
  have add : (b:Z3)+d=t := by simpa only [Nat.cast_add] using (mem_part.mp hx).2
  rcases mem_union.mp (s hb) with a|a
  · have zero : (b:Z3)=0 := (mem_part.mp a).2
    rw [zero,zero_add] at add
    exact mem_union_left _ (mem_image.mpr ⟨(b,d),mem_product.mpr
      ⟨mem_part.mpr ⟨hb,zero⟩,mem_part.mpr ⟨hd,add⟩⟩,rfl⟩)
  · have eq : (b:Z3)=r := (mem_part.mp a).2
    rw [eq] at add
    exact mem_union_right _ (mem_image.mpr ⟨(b,d),mem_product.mpr
      ⟨mem_part.mpr ⟨hb,eq⟩,mem_part.mpr ⟨hd,eq_sub_iff_add_eq.mpr ((add_comm ..).trans add)⟩⟩,rfl⟩)

theorem budget_sums {I B C D F : Finset ℕ} (s : I ⊆ sums B D ∪ sums C F) :
    I.card ≤ B.card * D.card + C.card * F.card :=
  (card_le_card s).trans ((card_union_le ..).trans
    (Nat.add_le_add (card_sums ..) (card_sums ..)))

theorem sums_zero (D : Finset ℕ) : sums {0} D = D := by
  ext x
  constructor
  · intro h
    obtain ⟨⟨a,d⟩,m,rfl⟩ := mem_image.mp h
    have z : a=0 := mem_singleton.mp (mem_product.mp m).1
    change a+d ∈ D
    rw [z,zero_add]
    exact (mem_product.mp m).2
  · exact fun h => mem_image.mpr
      ⟨(0,x),mem_product.mpr ⟨mem_singleton_self _,h⟩,Nat.zero_add _⟩

theorem choose_side (D : Finset ℕ) :
    ∃ r : Z3, r ≠ 0 ∧ r ≠ -r ∧
      (part D r).card ≤ (part D (-r)).card ∧
      (part D 0).card + (part D r).card + (part D (-r)).card = D.card := by
  have q : ∀ r : Z3, r ≠ 0 → r ≠ -r := by decide
  obtain ⟨r,nr,ht⟩ : ∃ r : Z3, r ≠ 0 ∧ (part D r).card ≤ (part D (-r)).card := by
    rcases le_total (part D 1).card (part D (-1)).card with v|v
    · exact ⟨1,by decide,v⟩
    · exact ⟨-1,by decide,by rwa [neg_neg]⟩
  refine ⟨r,nr,q r nr,ht,?_⟩
  have k : Disjoint (part D 0 ∪ part D r) (part D (-r)) :=
    disjoint_union_left.mpr ⟨apart (Ne.symm (neg_ne_zero.mpr nr)),apart (q r nr)⟩
  rw [← card_union_of_disjoint (apart nr.symm), ← card_union_of_disjoint k]
  have all : ∀ x y : Z3, y ≠ 0 → x=0 ∨ x=y ∨ x= -y := by decide
  congr 1
  ext x
  simp only [mem_union,mem_part]
  have := all x r nr
  tauto

end
end PrimeWindows.Gap.Extract.Modular.Triad
