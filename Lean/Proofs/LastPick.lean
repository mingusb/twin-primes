module
public import SevenCount

@[expose] public section


namespace PrimeWindows.Gap.Extract.Modular
open Finset Progression Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 2800

namespace Last

/-- Any position missed before the final greedy choice is at least as
large as that choice. This uses only the direction of the cover. -/
theorem fresh {D A I : Finset ℕ} (ne : A.Nonempty) (cover : I ⊆ sums A D)
    {x : ℕ} (h : x ∈ I) (m : x ∉ sums (A.erase (A.max' ne)) D) :
    ∀ s ∈ A.erase (A.max' ne), s < x := by
  obtain ⟨⟨i,d⟩,u,e⟩ := mem_image.mp (cover h)
  obtain ⟨ia,dd⟩ := mem_product.mp u
  change i + d = x at e
  have z : i = A.max' ne := by
    by_contra n
    exact m (mem_image.mpr ⟨(i,d),mem_product.mpr ⟨mem_erase.mpr ⟨n,ia⟩,dd⟩,e⟩)
  intro s hs
  obtain ⟨p,q⟩ := mem_erase.mp hs
  have w := le_max' A s q
  omega

theorem add_one {D A : Finset ℕ} (avoid : ¬ Meets (· ∈ D) A) (x : ℕ)
    (lt : ∀ s ∈ A, s < x) (m : x ∉ sums A D) :
    ¬ Meets (· ∈ D) (insert x A) := by
  rintro ⟨i,hi,j,hj,a,f⟩
  rcases mem_insert.mp hj with rfl|p
  · have w := (mem_insert.mp hi).resolve_left (ne_of_lt a)
    exact m (mem_image.mpr ⟨(i,j-i),mem_product.mpr ⟨w,f⟩,Nat.add_sub_of_le a.le⟩)
  rcases mem_insert.mp hi with rfl|q
  · exact (lt _ p).not_ge a.le
  exact avoid ⟨i,q,j,p,a,f⟩

/-- Two distinct replacements can both be used unless the difference
between them was already counted. -/
theorem pair {E : ℕ → Prop} {N L : ℕ} (a : Captures E) (h : 14*N ≤ L+2)
    {A : Finset ℕ} (sub : A ⊆ range (7*N)) (n : A.card = 89)
    (avoid : ¬ Meets (· ∈ allowed E L) A)
    (late : ∀ x ∈ range (7*N), x ∉ sums A (allowed E L) → ∀ s ∈ A, s < x)
    {i j : ℕ} (u : i ∈ range (7*N)) (v : j ∈ range (7*N))
    (b : i ∉ sums A (allowed E L)) (c : j ∉ sums A (allowed E L))
    (e : i < j) : j-i ∈ allowed E L := by
  by_contra no
  have s := late _ u b
  have t := late _ v c
  have k : ∀ x ∈ insert i A, x < j := by
    intro x hx
    rcases mem_insert.mp hx with rfl|m
    · exact e
    exact t x m
  have z : j ∉ sums (insert i A) (allowed E L) := by
    intro p
    obtain ⟨⟨x,d⟩,g,w⟩ := mem_image.mp p
    obtain ⟨xb,dd⟩ := mem_product.mp g
    change x ∈ insert i A at xb
    change x + d = j at w
    rcases mem_insert.mp xb with rfl|m
    · exact no (by rw [show j-x=d by omega]; exact dd)
    exact c (mem_image.mpr ⟨(x,d),mem_product.mpr ⟨m,dd⟩,w⟩)
  apply avoiding h (insert_subset v (insert_subset u sub))
    (add_one (add_one avoid i s b) j k z)
  apply Extract.even a
  rw [card_insert_of_notMem (fun g => lt_irrefl _ (k j g)),
      card_insert_of_notMem (fun g => lt_irrefl _ (s i g)),n]
#print axioms pair

end Last

end
end PrimeWindows.Gap.Extract.Modular
