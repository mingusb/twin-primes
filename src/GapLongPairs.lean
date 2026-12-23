import GapNarrow
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith

/-! How many pairs have to be paid for if we add marks?
Any 34 marks in a 155-wide interval would violate width34. -/
namespace PrimeWindows.Gap.Trace
open Finset

def long (H : Finset ℕ) (a : ℕ) := H.filter (fun b => 156 ≤ b-a)

def pairCount (H : Finset ℕ) := ∑ a ∈ H, (long H a).card

theorem inherits {s t : Finset ℕ} (h : Admissible t) (sub : s ⊆ t) : Admissible s := by
  intro p hp
  obtain ⟨a,l,w⟩ := h p hp
  exact ⟨a,l,fun k m => w k (sub m)⟩

theorem at_left {H : Finset ℕ} {a : ℕ} (adm : Admissible H)
    (first : ∀ i ∈ H, a ≤ i) : H.card ≤ 33 + (long H a).card := by
  let L := H.filter (fun b => b-a < 156)
  have few : L.card ≤ 33 := by
    by_contra! big
    obtain ⟨u,hu,v,hv,far⟩ := width34 (inherits adm (filter_subset _ _)) (show 34 ≤ L.card by omega)
    have b := first u (mem_filter.mp hu).1
    have e := (mem_filter.mp hv).2
    omega
  have sub : H ⊆ L ∪ long H a := by
    intro x hx
    rcases lt_or_ge (x-a) 156 with ok|ok
    · exact mem_union_left _ (mem_filter.mpr ⟨hx,ok⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨hx,ok⟩)
  exact ((card_le_card sub).trans (card_union_le ..)).trans (Nat.add_le_add_right few _)

theorem grow {H : Finset ℕ} (a : ℕ) (ma : a ∈ H) :
    (long H a).card + pairCount (H.erase a) ≤ pairCount H := by
  unfold pairCount
  rw [← add_sum_erase H _ ma]
  apply Nat.add_le_add_left
  apply sum_le_sum
  intro i _
  exact card_le_card (filter_subset_filter _ (erase_subset _ _))

theorem triangular (n : ℕ) {H : Finset ℕ} (adm : Admissible H)
    (many : 33+n ≤ H.card) : n*(n+1) ≤ 2*pairCount H := by
  induction n generalizing H with
  | zero => simp
  | succ n ih =>
    have nz := card_pos.mp (show 0 < H.card by omega)
    let a := H.min' nz
    have m : a ∈ H := H.min'_mem nz
    have t := at_left adm (show ∀ i ∈ H, a ≤ i from fun i h => H.min'_le i h)
    have v := ih (inherits adm (erase_subset a H)) (by rw [card_erase_of_mem m]; omega)
    have next : n+1 ≤ (long H a).card := by omega
    have e := grow a m
    nlinarith only [v,next,e]

theorem fraction {H : Finset ℕ} (adm : Admissible H) (many : 45 ≤ H.card) :
    H.card*(H.card-1) ≤ 26*pairCount H := by
  let x := H.card - 45
  have q := triangular (x+12) adm (by unfold x; omega)
  have e : H.card = x+45 := by unfold x; omega
  rw [e,show x+45-1 = x+44 by omega]
  nlinarith only [q, Nat.zero_le x,Nat.zero_le (x*x)]

#print axioms triangular
#print axioms fraction
end PrimeWindows.Gap.Trace
