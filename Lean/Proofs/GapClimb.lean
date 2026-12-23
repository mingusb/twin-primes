module
public import GapMesh
public import GapExactScope

@[expose] public section


/-! Accumulate the new rows after any compatible previous result.
Only the change in the count is used in the comparison with the
number of actual prime starts. -/
namespace PrimeWindows.Gap.Progression
open Finset Classical
noncomputable section

namespace Mesh

def Capacity (m : ℕ) : Prop :=
  ∀ z, ∃ k, ∀ x ≥ k, 3 ≤ (many z m x).card

def edge (z : ℕ) := 252+210*z

theorem step {x m z : ℕ} (num : 3 ≤ (many (z+1) m x).card) :
    (seen m x (edge z)).card + 3 ≤ (seen m x (edge (z+1))).card := by
  let f := fun i => start (z+1)+2*i
  have sub : (many (z+1) m x).image f ⊆ seen m x (edge (z+1)) \ seen m x (edge z) := by
    intro g h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    have v := (mem_filter.mp hi).2
    have eq : edge (z+1) = start (z+1)+208 := by unfold edge start; omega
    rw [eq]
    refine mem_sdiff.mpr ⟨v,?_⟩
    intro p
    have l := (mem_Icc.mp (mem_filter.mp p).1).2
    unfold f start edge at l
    omega
  have u := card_le_card sub
  have inj : Function.Injective f := by intro i j h; unfold f at h; omega
  rw [card_image_of_injective _ inj,card_sdiff_of_subset (seen_mono _ _
    (show edge z ≤ edge (z+1) by unfold edge; omega))] at u
  omega

theorem climb {m : ℕ} (ok : Capacity m) (b z : ℕ) :
    ∃ k, ∀ x ≥ k, (seen m x (edge b)).card + 3*z ≤ (seen m x (edge (b+z))).card := by
  induction z with
  | zero => exact ⟨0,by simp⟩
  | succ z ih =>
    obtain ⟨a,ha⟩ := ih
    obtain ⟨k,hk⟩ := ok (b+z+1)
    refine ⟨max a k,fun x hx => ?_⟩
    have v := step (hk x (by omega))
    have u := ha x (by omega)
    rw [← Nat.add_assoc]
    omega

def extra (D : ℕ) := 3*((D-252)/210) + (D-edge ((D-252)/210))/156

def need (D : ℕ) := max (requiredSizes D) (6 + extra D)

theorem from_252 {m D : ℕ} (src : LocalScores) (no : ¬RecursWithin 154)
    (pos : 0 < m) (ok : Capacity m) (le : 252 ≤ D) :
    ∃ k, ∀ x ≥ k, (seen m x 252).card + extra D ≤ (seen m x D).card := by
  let z := (D-252)/210
  have even : edge z % 2 = 0 := by unfold edge; omega
  have l : edge z ≤ D := by unfold edge z; omega
  obtain ⟨a,ha⟩ := climb ok 0 z
  obtain ⟨b,hb⟩ := more_here src no pos even D l
  refine ⟨max a b,fun x hx => ?_⟩
  have c := ha x (by omega)
  rw [zero_add,show edge 0 = 252 by rfl] at c
  change (seen m x 252).card + (3*z + (D-edge z)/156) ≤ _
  have t := hb x (by omega)
  omega

theorem count {m D : ℕ} (src : LocalScores) (no : ¬RecursWithin 154)
    (pos : 0 < m) (ok : Capacity m) (le : 208 ≤ D) :
    ∃ k, ∀ x ≥ k, need D ≤ (seen m x D).card := by
  obtain ⟨a,ha⟩ := see_all src no pos le
  by_cases big : 252 ≤ D
  · obtain ⟨b,hb⟩ := from_252 src no pos ok big
    obtain ⟨k,hk⟩ := see_six src no pos
    refine ⟨a+b+k,fun x hx => max_le (ha x (by omega)) ?_⟩
    have z := (hk x (by omega)).trans (card_le_card (seen_mono m x (by decide : 208 ≤ 252)))
    exact (Nat.add_le_add_right z _).trans (hb x (by omega))
  refine ⟨a,fun x hx => ?_⟩
  convert ha x hx using 1
  unfold need requiredSizes extra edge
  omega

theorem million : need 1000000 = 14286 := by decide +kernel

#print axioms step
#print axioms count
#print axioms million
end Mesh

end
end PrimeWindows.Gap.Progression
