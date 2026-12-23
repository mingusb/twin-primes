import GapPhases
import GapClimb

/-! In every sufficiently late window, every fixed block of 105
even distances starting at 44 modulo 210 contributes at least
three different consecutive gaps if 154 fails. -/
namespace PrimeWindows.Gap.Progression
open Finset Classical
noncomputable section

namespace Mesh

open Multi SieveKit ShiftTransfer ShiftTest Benchmark

theorem capacity (src : LocalScores) (no : ¬RecursWithin 154)
    {m : ℕ} (pos : 0 < m) : Capacity m :=
  fun z => instances fullCover obliged src no z pos

theorem observed (src : LocalScores) (no : ¬RecursWithin 154)
    {m D : ℕ} (pos : 0 < m) (le : 208 ≤ D) :
    ∃ k, ∀ x ≥ k, need D ≤ (seen m x D).card :=
  count src no pos (capacity src no pos) le

theorem recurring (src : LocalScores) (no : ¬RecursWithin 154)
    {D : ℕ} (le : 208 ≤ D) : need D ≤ (spectrum D).card := by
  obtain ⟨a,ha⟩ := observed src no (by decide : 0 < 1) le
  obtain ⟨b,hb⟩ := recurrence_cutoff (Icc 156 D)
  refine (ha (a+b) (by omega)).trans (card_le_card ?_)
  intro d h
  obtain ⟨r,n,i,q⟩ := mem_filter.mp h
  have win := i.1
  have v := hb n (n+d) (by omega) q (by simpa using r)
  exact mem_filter.mpr ⟨r,by simpa using v⟩

theorem exact_price (src : LocalScores) (no : ¬RecursWithin 154)
    {D : ℕ} (le : 252 ≤ D) :
    ∃ k, ∀ x ≥ k, (near 252 x).card + extra D ≤ (near D x).card := by
  have pos : 0 < 1 := by decide
  obtain ⟨k,hk⟩ := from_252 src no pos (capacity src no pos) le
  refine ⟨k,fun x hx => ?_⟩
  have u := hk x hx
  have v := wider_cost (x := x) pos le
  have mon : near 252 x ⊆ near D x := by
    intro n hn
    obtain ⟨a,p,q,i,j,w⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨a,p,q,i,by omega,w⟩
  have z := card_le_card mon
  omega

theorem million_extra : extra 1000000 = 14280 := by decide +kernel

#print axioms recurring
#print axioms observed
#print axioms exact_price
end Mesh

end
end PrimeWindows.Gap.Progression
