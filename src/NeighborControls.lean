import NeighborTarget

/-! Matched negative controls. A long common progression is separated
from several isolated markers. Moving one member of each marker pair
by more than 8j reverses the outcome at gap two without changing a single start
at any of the other monitored gaps. The sets are artificial. They do
not claim to pass the arithmetic tests, or to contain the primes. -/
namespace Near.Controls
open Finset

def copies (j : ℕ) := 2^j / (32*j)
def first (j : ℕ) := 2 * start j + 1
def row (j : ℕ) := (range (16*copies j)).image fun i => first j + 64*i

def anchor (j i : ℕ) := first j + 1024*copies j + 8*j + (20*j+4)*i
def marks (j t : ℕ) := (range (copies j)).image fun i => anchor j i + t
def data (j g : ℕ) := row j ∪ (marks j 0 ∪ marks j g)

variable {j t g i k p q : ℕ}

theorem spacing (lt : i < k) : anchor j i + 20*j+4 ≤ anchor j k := by
  have h := Nat.mul_le_mul_left (20*j+4) (show i+1 ≤ k from lt)
  rw [mul_add,mul_one] at h
  unfold anchor
  omega

theorem unique {t : ℕ} : Function.Injective fun i => anchor j i + t := by
  intro i k h
  dsimp only at h
  rcases lt_trichotomy i k with lt|e|gt
  · have := spacing (j:=j) lt
    omega
  · exact e
  have := spacing (j:=j) gt
  omega

theorem size_marks (j t : ℕ) : (marks j t).card = copies j := by
  rw [marks,card_image_of_injective _ unique,card_range]

theorem separated (hp : p ∈ row j) (hq : q ∈ marks j t) : p+8*j < q := by
  obtain ⟨i,h,rfl⟩ := mem_image.mp hp
  obtain ⟨k,_,rfl⟩ := mem_image.mp hq
  have := mem_range.mp h
  unfold anchor
  omega

theorem distance (a : p ∈ marks j i) (b : q ∈ marks j k)
    (hi : i ≤ 12*j+2) (hk : k ≤ 12*j+2) (lo : p ≤ q) (up : q ≤ p+8*j) :
    q + i = p + k := by
  obtain ⟨u,_,rfl⟩ := mem_image.mp a
  obtain ⟨v,_,rfl⟩ := mem_image.mp b
  rcases lt_trichotomy u v with lt|e|gt
  · have := spacing (j:=j) lt
    omega
  · subst u
    omega
  have := spacing (j:=j) gt
  omega

theorem split_rows (j g : ℕ) : Disjoint (row j) (marks j 0 ∪ marks j g) := by
  refine disjoint_left.mpr fun p a b => ?_
  rcases mem_union.mp b with h|h <;> have := separated a h <;> omega

theorem split_marks (hg : 0 < g) (cap : g ≤ 12*j+2) : Disjoint (marks j 0) (marks j g) := by
  refine disjoint_left.mpr fun p a b => ?_
  have := distance a b (by omega) cap le_rfl (by omega)
  omega

theorem size (hg : 0 < g) (cap : g ≤ 12*j+2) :
    (data j g).card = 18*copies j := by
  rw [data,card_union_of_disjoint (split_rows j g),card_union_of_disjoint (split_marks hg cap),
    size_marks,size_marks,row,card_image_of_injective _ (by intro a b h; dsimp only at h; omega),card_range]
  omega

theorem pattern (hj : 0 < j) (cap : g ≤ 12*j+2)
    (hi : 1 ≤ i) (top : i ≤ 4*j) (hp : p ∈ hits (data j g) i) :
    p ∈ hits (row j) i ∨ (p ∈ marks j 0 ∧ 2*i = g) := by
  obtain ⟨a,b⟩ := mem_filter.mp hp
  rcases mem_union.mp a with h|h
  · rcases mem_union.mp b with h'|h'
    · exact Or.inl (mem_filter.mpr ⟨h,h'⟩)
    rcases mem_union.mp h' with v|v <;> have := separated h v <;> omega
  rcases mem_union.mp b with h'|h'
  · rcases mem_union.mp h with v|v <;> have := separated h' v <;> omega
  right
  rcases mem_union.mp h with u|u <;> rcases mem_union.mp h' with v|v <;>
    have z := distance u v (by omega) (by omega) (by omega) (by omega)
  · omega
  · exact ⟨u,by omega⟩
  · omega
  · omega

theorem no_row (j : ℕ) : hits (row j) 1 = ∅ := by
  apply eq_empty_of_forall_notMem
  intro p hp
  obtain ⟨u,v⟩ := mem_filter.mp hp
  obtain ⟨i,_,a⟩ := mem_image.mp u
  obtain ⟨k,_,b⟩ := mem_image.mp v
  omega

theorem exact_two (hj : 0 < j) : hits (data j 2) 1 = marks j 0 := by
  ext p
  constructor
  · intro hp
    rcases pattern hj (by omega) le_rfl (by omega) hp with h|h
    · simp [no_row] at h
    exact h.1
  intro hp
  refine mem_filter.mpr ⟨mem_union_right _ (mem_union_left _ hp),mem_union_right _
    (mem_union_right _ ?_)⟩
  obtain ⟨u,h,rfl⟩ := mem_image.mp hp
  exact mem_image.mpr ⟨u,h,rfl⟩

theorem no_two (hj : 0 < j) (far : 8*j < g ∧ g ≤ 12*j+2) : hits (data j g) 1 = ∅ := by
  apply eq_empty_of_forall_notMem
  intro p hp
  rcases pattern hj far.2 le_rfl (by omega) hp with h|h
  · simp [no_row] at h
  omega

theorem other_eq (kind : g = 2 ∨ 8*j < g ∧ g ≤ 12*j+2) (hi : 2 ≤ i) (top : i ≤ 4*j) :
    hits (data j g) i = hits (row j) i := by
  ext p
  constructor
  · intro h
    exact (pattern (by omega) (by omega) (by omega) top h).resolve_right (by omega)
  intro h
  obtain ⟨u,v⟩ := mem_filter.mp h
  exact mem_filter.mpr ⟨mem_union_left _ u,mem_union_left _ v⟩

theorem same_starts (far : 8*j < g ∧ g ≤ 12*j+2) (hi : 2 ≤ i) (top : i ≤ 4*j) :
    hits (data j 2) i = hits (data j g) i :=
  (other_eq (Or.inl rfl) hi top).trans (other_eq (Or.inr far) hi top).symm

#print axioms same_starts
#print axioms exact_two
#print axioms no_two
end Near.Controls
