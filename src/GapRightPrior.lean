import GapMissing

/-! Compare like with like. Projecting the new labels to right-prime
remainders modulo 73 recovers the old block test. -/
namespace PrimeWindows.Gap.Progression.Right
open Finset Classical
open JointCRT Extract ShiftTest Bands
noncomputable section
open Multi

def rangeStart (i : ℕ) := 156+156*i
def previousTags (x i : ℕ) := endings 1 73 x (rangeStart i)
def view (c : Code) := (⟨c.2,(c.1+tip c.2)%73⟩ : Code)

theorem project {x n : ℕ} (count : n ≤ 6409) (late : 1000000 ≤ x) :
    (range n).sigma (previousTags x) ⊆ (labelsSeen x).image view := by
  rintro ⟨i,b⟩ m
  obtain ⟨l,y⟩ := mem_sigma.mp m
  change i ∈ range n at l
  change b ∈ previousTags x i at y
  have u := mem_range.mp l
  obtain ⟨z,mem,rfl⟩ := mem_image.mp y
  obtain ⟨h,k⟩ := mem_filter.mp mem
  obtain ⟨t,w⟩ := mem_filter.mp h
  obtain ⟨a,d,g⟩ := facts t
  have e := mem_Icc.mp d
  have lo := (mem_Ioc.mp a).1
  unfold rangeStart at k e
  have j : index z = i := by unfold index;omega
  have r : z ∈ longer 1 x 1000000 :=
    mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr
      ⟨mem_product.mpr ⟨a,mem_Icc.mpr (by omega)⟩,g⟩,w⟩,by omega⟩
  refine mem_image.mpr ⟨labelOf z,mem_image.mpr ⟨z,r,rfl⟩,?_⟩
  have pp : 73 ∣ modulus mods := by rw [bigM];decide
  have h' : (z.1+z.2-tip i)%modulus mods ≡ z.1+z.2-tip i [MOD 73] :=
    Nat.ModEq.of_dvd pp (Nat.mod_mod ..)
  have p := h'.add_right (tip i)
  rw [Nat.sub_add_cancel (by unfold tip;omega)] at p
  change (⟨index z,(readClass z+tip (index z))%73⟩ : Code) = _
  unfold readClass
  rw [j]
  exact congrArg (fun b => (⟨i,b⟩ : Code)) (show _ = _ from p)

theorem previous_floor (src : LocalScores) (no : ¬RecursWithin 154) :
    ∃ k, ∀ x ≥ k, 249951 ≤ (labelsSeen x).card := by
  have each (i : ℕ) (_h : i ∈ range 6409) : ∃ k, ∀ x ≥ k, 39 ≤ (previousTags x i).card :=
    every_clock src no (by decide : Nat.Prime 73) (by decide : 0 < 1)
      (by unfold rangeStart;omega : rangeStart i % 2 = 0)
  obtain ⟨k,h⟩ := common (range 6409)
    (P := fun i x => 39 ≤ (previousTags x i).card) each
  refine ⟨k+1000000,fun x hx => ?_⟩
  have t := (card_le_card (project (x:=x) (le_refl 6409) (by omega))).trans card_image_le
  rw [card_sigma] at t
  have u : ∑ _i ∈ range 6409, (39:ℕ) ≤ ∑ i ∈ range 6409, (previousTags x i).card :=
    sum_le_sum (h x (by omega))
  rw [sum_const,smul_eq_mul,card_range] at u
  exact u.trans t

#print axioms previous_floor

end
end PrimeWindows.Gap.Progression.Right
