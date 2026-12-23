module
public import GapTaggedPair

@[expose] public section


/-! Extend a cluster of 33 marks by one variable site x+d. For a
given small prime either the cluster misses two classes, or the
one way to fill its last class is on an explicit list of exceptions.
A separate proof checks that the lists never all apply at once. -/
namespace PrimeWindows.Gap.Progression
open Finset Classical
noncomputable section

abbrev Exceptions := List (ℕ × ℕ)

def Blocked (x : ℕ) (E : Exceptions) : Prop := ∃ e ∈ E, x % e.1 = e.2

def Extends (E : Exceptions) : Prop :=
  ∃ U : Finset ℕ, ∃ d ≤ 154, U.card = 33 ∧ (∀ u ∈ U, u ≤ d) ∧
    ∀ x, x%2 = 0 → ¬Blocked x E → Admissible (insert (x+d) U)

theorem extension_check (E : Exceptions) (U : Finset ℕ) (d : ℕ)
    (low : d ≤ 154) (card : U.card = 33) (fits : ∀ u ∈ U, u ≤ d)
    (check : ∀ p ∈ range 35, Nat.Prime p →
      ∃ r ∈ range p, (∀ u ∈ U, u%p ≠ r) ∧
        ((∃ s ∈ range p, s ≠ r ∧ ∀ u ∈ U, u%p ≠ s) ∨
         (∀ v ∈ range p, (v+d)%p = r → (p = 2 ∧ v = 1) ∨ (p,v) ∈ E))) :
    Extends E := by
  refine ⟨U,d,low,card,fits,fun x even free => ?_⟩
  apply lift_check
  intro p m hp
  have ub : (insert (x+d) U).card ≤ U.card+1 := card_insert_le ..
  have pm := mem_range.mp m
  obtain ⟨r,hr,miss,alt⟩ := check p (mem_range.mpr (by omega)) hp
  by_cases bad : (x+d)%p = r
  · rcases alt with ⟨s,hs,ne,skip⟩|all
    · refine ⟨s,hs,?_⟩
      intro u hu
      rcases mem_insert.mp hu with h|h
      · rw [h,bad]
        exact ne.symm
      exact skip u h
    have e : (x%p+d)%p = r := by rwa [Nat.mod_add_mod]
    rcases all (x%p) (mem_range.mpr (Nat.mod_lt _ hp.pos)) e with ⟨a,b⟩|em
    · rw [a,even] at b
      contradiction
    exact (free ⟨(p,x%p),em,rfl⟩).elim
  refine ⟨r,hr,fun u hu => ?_⟩
  rcases mem_insert.mp hu with h|h
  · rwa [h]
  exact miss u h


#print axioms extension_check


end
end PrimeWindows.Gap.Progression
