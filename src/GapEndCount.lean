import GapRightEnds

/-! Keep each new block disjoint from every earlier one by its size.
Inside one block use ending residues, with no assumption that the
required prime pairs have different gap sizes. -/
namespace PrimeWindows.Gap.Progression.Bands
open Finset Classical Multi SieveKit ShiftTransfer ShiftTest Benchmark
noncomputable section

def longer (m x b : ℕ) := (inWindow m x b).filter (fun z => 156 < z.2)

theorem longer_facts {m x b : ℕ} {z : Event} (h : z ∈ longer m x b) :
    156 < z.2 ∧ z.2 ≤ b := by
  have u := mem_filter.mp h
  exact ⟨u.2,(mem_Icc.mp (facts (mem_filter.mp u.1).1).2.1).2⟩

theorem longer_mono (m x : ℕ) : Monotone (longer m x) := by
  intro a b le z hz
  obtain ⟨h,k⟩ := mem_filter.mp hz
  obtain ⟨u,w⟩ := mem_filter.mp h
  obtain ⟨i,y,q⟩ := facts u
  have pair := mem_Icc.mp y
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr
    ⟨mem_product.mpr ⟨i,mem_Icc.mpr ⟨pair.1,pair.2.trans le⟩⟩,q⟩,w⟩,k⟩

theorem one_increment {m p x b : ℕ} (l : 156 ≤ b) :
    (longer m x b).card + (endings m p x b).card ≤ (longer m x (b+156)).card := by
  let A := (inWindow m x (b+156)).filter fun z => b < z.2
  have small : (endings m p x b).card ≤ A.card := card_image_le
  have low : Disjoint (longer m x b) A :=
    disjoint_left.mpr fun z hz h => (not_lt.mpr (longer_facts hz).2) (mem_filter.mp h).2
  have sub : longer m x b ∪ A ⊆ longer m x (b+156) := by
    intro z hz
    rcases mem_union.mp hz with h|h
    · exact longer_mono m x (by omega) h
    obtain ⟨q,u⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨q,l.trans_lt u⟩
  have l := card_le_card sub
  rw [card_union_of_disjoint low] at l
  exact (Nat.add_le_add_left small _).trans l

theorem increments (src : LocalScores) (no : ¬RecursWithin 154)
    {p m : ℕ} (pr : p.Prime) (pos : 0 < m) (b : ℕ) (lo : 156 ≤ b) (even : b%2 = 0)
    (D : ℕ) (le : b ≤ D) :
    ∃ k, ∀ x ≥ k, (longer m x b).card + (D-b)/156 * (p-34) ≤ (longer m x D).card := by
  have steps (i : ℕ) : ∃ k, ∀ x ≥ k,
      (longer m x b).card + i*(p-34) ≤ (longer m x (b+156*i)).card := by
    induction i with
    | zero => exact ⟨0,by simp⟩
    | succ j ih =>
      obtain ⟨a,ha⟩ := ih
      obtain ⟨t,ht⟩ := every_clock src no pr pos (by omega : (b+156*j)%2 = 0)
      refine ⟨a+t,fun x hx => ?_⟩
      have c := one_increment (m := m) (p := p) (x := x) (by omega : 156 ≤ b+156*j)
      have q := Nat.add_le_add (ha x (by omega)) (ht x (by omega))
      rw [Nat.succ_mul,Nat.mul_succ,← Nat.add_assoc,← Nat.add_assoc]
      exact q.trans c
  obtain ⟨k,h⟩ := steps ((D-b)/156)
  refine ⟨k,fun x hx => ?_⟩
  exact (h x hx).trans (card_le_card (longer_mono _ _ (by omega)))

theorem late_million (src : LocalScores) (no : ¬RecursWithin 154)
    {m : ℕ} (pos : 0 < m) :
    ∃ k, ∀ x ≥ k, 249951 ≤ (longer m x 1000000).card := by
  obtain ⟨k,h⟩ := increments src no (by decide : Nat.Prime 73) pos
    156 le_rfl (by decide) 1000000 (by decide)
  refine ⟨k,fun x hx => ?_⟩
  exact (Nat.le_add_left _ _).trans (h x hx)

#print axioms one_increment
#print axioms increments
#print axioms late_million

end
end PrimeWindows.Gap.Progression.Bands
