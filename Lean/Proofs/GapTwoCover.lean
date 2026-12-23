module
public import GapIntervals

@[expose] public section


/-! Suppose at most two different gap sizes meet every constraint.
Choose the first one in the first row. All rows missing this choice
must contain the other one. Intersecting their bit masks tests this
without branching over the second choice. -/
namespace PrimeWindows.Gap.Progression
open Finset Classical
noncomputable section

namespace Mesh

def left (i n : ℕ) : List ℕ → ℕ
  | [] => 2^n-1
  | r :: rs => if r.testBit i then left i n rs else r &&& left i n rs

def check (n : ℕ) : List ℕ → Bool
  | [] => false
  | r :: rs => (List.range n).all (fun i => !(r.testBit i) || left i n rs == 0)

theorem keep {i j n : ℕ} (lt : j < n) (rs : List ℕ)
    (a : ∀ r ∈ rs, Nat.testBit r i = true ∨ Nat.testBit r j = true) :
    (left i n rs).testBit j = true := by
  induction rs with
  | nil => simp [left,lt]
  | cons r rs ih =>
    have u := ih fun t h => a _ (List.mem_cons_of_mem _ h)
    rw [left]
    split
    · exact u
    next h => simp [(a r (List.mem_cons_self ..)).resolve_left h,u]

theorem second {A : Finset ℕ} {i : ℕ} (hi : i ∈ A) (small : A.card ≤ 2) :
    ∃ j ∈ A, ∀ z ∈ A, z = i ∨ z = j := by
  have h : (A.erase i).card ≤ 1 := by rw [card_erase_of_mem hi]; omega
  rcases (A.erase i).eq_empty_or_nonempty with a|⟨j,m⟩
  · refine ⟨i,hi,fun z hz => Or.inl ?_⟩
    by_contra ne
    have t := mem_erase.mpr ⟨ne,hz⟩
    simp [a] at t
  refine ⟨j,(mem_erase.mp m).2,fun z hz => or_iff_not_imp_left.mpr fun ne => ?_⟩
  exact card_le_one.mp h z (mem_erase.mpr ⟨ne,hz⟩) j m

theorem check_sound {n : ℕ} {rs : List ℕ} (ok : check n rs = true)
    (A : Finset ℕ) (sub : A ⊆ range n)
    (hit : ∀ r ∈ rs, ∃ i ∈ A, Nat.testBit r i = true) : 3 ≤ A.card := by
  cases rs with
  | nil => simp [check] at ok
  | cons r tail =>
    obtain ⟨i,m,b⟩ := hit _ (List.mem_cons_self ..)
    by_contra! bad
    obtain ⟨j,q,h⟩ := second m (by omega)
    have k := List.all_eq_true.mp (show (List.range n).all
      (fun i => !(r.testBit i) || left i n tail == 0) = true from ok) i
      (List.mem_range.mpr (mem_range.mp (sub m)))
    have zero : left i n tail = 0 := by simpa [b] using k
    have hold (t) (mt : t ∈ tail) : Nat.testBit t i = true ∨ Nat.testBit t j = true := by
      obtain ⟨z,l,u⟩ := hit t (List.mem_cons_of_mem _ mt)
      rcases h z l with rfl|rfl
      · exact Or.inl u
      exact Or.inr u
    have p := keep (mem_range.mp (sub q)) tail hold
    simp [zero] at p

#print axioms check_sound
end Mesh

end
end PrimeWindows.Gap.Progression
