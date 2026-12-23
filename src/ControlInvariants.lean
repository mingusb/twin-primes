import NeighborControls

/-! These controls match the coarse population bound and residue counts.
Choose the shift of a marker to be a multiple of the common period. Matching marginals alone cannot estimate the missing lag. -/
namespace Near.Controls
open Finset ShiftTest.Facts.Products
variable {j g m : ℕ}

theorem nonempty (hj : 512 ≤ j) : 0 < copies j := by
  have h := Sparse.enough (show 8 ≤ j by omega)
  exact Nat.div_pos (by nlinarith) (by omega)

theorem dense (hj : 512 ≤ j) (hg : 0 < g) (cap : g ≤ 12*j+2) :
    3*2^j ≤ 8*j*(data j g).card := by
  have top : 96*j ≤ 2^j := by nlinarith [Sparse.enough (show 8 ≤ j by omega)]
  have div := Nat.lt_mul_div_succ (2^j) (by omega : 0 < 32*j)
  rw [size hg cap]
  unfold copies
  nlinarith

theorem uniform (hj : 512 ≤ j) :
    2*start j+(20*j+1028)*copies j ≤ 2^j := by
  have a : 8*start j ≤ 2^j :=
    (Nat.mul_le_mul_right _ (by omega : 8 ≤ 8*j)).trans (Nat.mul_div_le _ _)
  have b : 32*j*copies j ≤ 2^j := Nat.mul_div_le _ _
  have c := Nat.mul_le_mul_right (copies j) (by omega : 20*j+1028 ≤ 24*j)
  nlinarith

theorem situated (hj : 512 ≤ j) (kind : g ≤ 12*j+2 ∧ g%2=0) :
    ∀ p ∈ data j g, start j < p ∧ p ≤ 2^j ∧ p%2 = 1 := by
  intro p hp
  have lo := uniform hj
  have h (t : ℕ) (a : t ≤ 12*j+2 ∧ t%2=0) (b : p ∈ marks j t) :
      start j < p ∧ p ≤ 2^j ∧ p%2 = 1 := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp b
    have w := Nat.mul_le_mul_left (20*j+4) (show i+1 ≤ copies j from mem_range.mp hi)
    rw [mul_add,mul_one] at w
    have u : (20*j+4)*copies j + 1024*copies j = (20*j+1028)*copies j := by ring
    have v : (20*j+4)*i = 2*((10*j+2)*i) := by ring
    unfold anchor first
    omega
  rcases mem_union.mp hp with r|b
  · obtain ⟨i,hi,rfl⟩ := mem_image.mp r
    have := mem_range.mp hi
    have := Nat.mul_le_mul_right (copies j) (by omega : 1024 ≤ 20*j+1028)
    unfold first
    omega
  rcases mem_union.mp b with v|v
  · exact h 0 (by omega) v
  · exact h g kind v

def frequency (S : Finset ℕ) (m a : ℕ) := (S.filter fun x => x%m = a).card

theorem add_counts (hg : 0 < g) (cap : g ≤ 12*j+2) (a : ℕ) :
    frequency (data j g) m a = frequency (row j) m a +
      (frequency (marks j 0) m a + frequency (marks j g) m a) := by
  unfold data frequency
  rw [filter_union,card_union_of_disjoint (disjoint_filter_filter (split_rows j g)),
    filter_union,card_union_of_disjoint (disjoint_filter_filter (split_marks hg cap))]

theorem same_residues (far : 8*j < g ∧ g ≤ 12*j+2) (h : 2 ≡ g [MOD m]) (a : ℕ) :
    frequency (data j 2) m a = frequency (data j g) m a := by
  rw [add_counts (by decide) (by omega),add_counts (by omega) far.2]
  congr 2
  unfold frequency marks
  rw [filter_image,filter_image,card_image_of_injective _ unique,card_image_of_injective _ unique]
  apply congrArg card
  apply filter_congr
  intro i _
  exact (congrArg (· = a) (h.add_left (anchor j i))).to_iff

theorem matching (hj : 512 ≤ j) (far : 8*j < g ∧ g ≤ 12*j+2) :
    (data j 2).card = (data j g).card ∧
    nearby j (data j 2) = nearby j (data j g) ∧
    (hits (data j 2) 1).card = copies j ∧
    (hits (data j g) 1).card = 0 := by
  have pos : 0 < j := by omega
  refine ⟨by rw [size (by decide) (by omega),size (by omega) far.2],?_,
    by rw [exact_two pos,size_marks],by rw [no_two pos far,card_empty]⟩
  apply sum_congr rfl
  intro i hi
  obtain ⟨ne,h⟩ := mem_erase.mp hi
  have v := mem_Icc.mp h
  rw [same_starts far (by omega) v.2]

#print axioms dense
#print axioms situated
#print axioms same_residues
#print axioms matching
end Near.Controls
