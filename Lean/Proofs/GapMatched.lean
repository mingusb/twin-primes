module
public import GapCharging

@[expose] public section


/-! Match every label at the same scale. The lower bounds on starts
with a nearby successor and on starts without one are disjoint. -/
namespace PrimeWindows.Gap.Progression.Right
open Finset Classical
open JointCRT Extract ShiftTest Bands
noncomputable section
open Multi Benchmark

attribute [local irreducible] classSet entries

theorem data_of {c : Code} (h : c ∈ entries) :
    c.1 < modulus mods ∧ c.2 < 6409 ∧
    ∃ H : Finset ℕ, H.card = 34 ∧ (∀ p ∈ mods, good H p c.1) ∧
      ∀ u ∈ H, u = tip c.2 ∨ u ≤ 154 := by
  rw [entries,mem_sigma] at h
  obtain ⟨m,i⟩ := h
  rw [classSet] at m
  obtain ⟨r,h,v⟩ := origin m
  have s := all_verified _ h
  obtain ⟨c1,_,c2⟩ := usable s v i
  refine ⟨(start_facts s v).1,mem_range.mp (mem_filter.mp i).1,app r c.2,c1,c2,?_⟩
  intro u hu
  exact (mem_insert.mp hu).imp_right (s.2.2.1 u)

def Both (x M : ℕ) :=
  591387840 ≤ (longer 1 x 1000000).card ∧
  (near M x).card + 591387840 ≤ (primes x).card

theorem both_counts (src : LocalScores) (no : ¬RecursWithin 154) (M : ℕ) :
    ∃ k, ∀ x ≥ k, Both x M := by
  have covers (c : Code) (h : c ∈ entries) : ∃ k, ∀ x ≥ k, Covered x M c := by
    obtain ⟨_,s,H,z,v,w⟩ := data_of h
    exact placed src no s z v w M
  obtain ⟨k,t⟩ := common entries (P := fun c x => Covered x M c) covers
  refine ⟨k,fun x hx => ?_⟩
  obtain ⟨a,b⟩ := pair_price (fun c (h : c ∈ entries) => (data_of h).1) (t x hx)
  exact ⟨many_entries.trans a,(Nat.add_le_add_left many_entries _).trans b⟩



#print axioms data_of

end
end PrimeWindows.Gap.Progression.Right
