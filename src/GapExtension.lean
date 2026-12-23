import GapTaggedPair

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

theorem Extends.forces {E : Exceptions} (ok : Extends E) (src : LocalScores)
    (no : ¬RecursWithin 154) {x : ℕ} (pos : 0 < x) (even : x%2 = 0)
    (free : ¬Blocked x E) :
    ∃ g ∈ spectrum (x+154), x ≤ g := by
  obtain ⟨U,d,low,card,fits,ext⟩ := ok
  have nz : x+d ∉ U := by
    intro h
    have l := fits _ h
    omega
  have count : (insert (x+d) U).card = 34 := by rw [card_insert_of_notMem nz,card]
  have bound (h : ℕ) (mh : h ∈ insert (x+d) U) : h ≤ x+154 := by
    rcases mem_insert.mp mh with m|m
    · omega
    have l := fits h m
    omega
  obtain ⟨i,mi,j,mj,long,hit⟩ := recurring_difference src no count (ext _ even free) bound
  refine ⟨j-i,hit,?_⟩
  rcases mem_insert.mp mj with r|r
  · rcases mem_insert.mp mi with s|s
    · omega
    have l := fits i s
    omega
  have l := fits j r
  omega

#print axioms extension_check
#print axioms Extends.forces


end
end PrimeWindows.Gap.Progression
