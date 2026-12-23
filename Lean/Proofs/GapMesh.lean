module
public import GapStencil

@[expose] public section


/-! All rows in the same bundle apply together to one window.
The divisibility exceptions in G must all be absent. -/
namespace PrimeWindows.Gap.Progression
open Finset Classical
noncomputable section

namespace Mesh

def many (z m x : ℕ) : Finset ℕ :=
  (range 105).filter fun i => start z + 2*i ∈ seen m x (start z + 208)

def Breaks (G : Exceptions) : Prop :=
  ∀ z, ¬Blocked (start z) G → LocalScores → ¬RecursWithin 154 →
    ∀ m, 0 < m → ∃ k, ∀ x ≥ k, 3 ≤ (many z m x).card

theorem fits_guard {G E : Exceptions} {r : ℕ} (ok : Fixed E r)
    (sub : ∀ e ∈ E, e ∈ G) : Fixed G r := by
  intro z free
  apply ok
  rintro ⟨e,t,w⟩
  exact free ⟨e,sub e t,w⟩

theorem force {G : Exceptions} (R : List ℕ) (all : ∀ M ∈ R, Fixed G M)
    (check_ok : check 105 R = true) : Breaks G := by
  intro z free src no m pos
  have a : ∀ r ∈ R.map (row (start z) 105), Witness (start z+208) r := by
    intro r hr
    obtain ⟨M,h,rfl⟩ := List.mem_map.mp hr
    exact all M h z free
  obtain ⟨k,hk⟩ := see_rows src no pos a
  refine ⟨k,fun x hx => check_sound check_ok _ (filter_subset _ _) ?_⟩
  intro r hr
  obtain ⟨g,hg,c⟩ := hk x hx _ (List.mem_map_of_mem hr)
  obtain ⟨i,a,rfl⟩ := List.mem_map.mp hg
  obtain ⟨lo,b⟩ := mem_filter.mp (mem_toList.mp a)
  exact ⟨i,mem_filter.mpr ⟨lo,c⟩,b⟩

theorem instances {F : List Exceptions} {s : ℕ} (proof : impossible s F = true)
    (ok : ∀ G ∈ F, Breaks G) (src : LocalScores) (no : ¬RecursWithin 154)
    (z : ℕ) {m : ℕ} (pos : 0 < m) : ∃ k, ∀ x ≥ k, 3 ≤ (many z m x).card := by
  obtain ⟨G,h,good⟩ := impossible_sound (x := start z) proof
  exact ok G h z good src no m pos

#print axioms instances
#print axioms force
end Mesh

end
end PrimeWindows.Gap.Progression
