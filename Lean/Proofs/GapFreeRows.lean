module
public import GapArray

@[expose] public section


/-! Count classes of *translations*, before requiring the remote
position to be coprime to the modulus. The 33 nearby sites may
have several admissible translations. -/
namespace PrimeWindows.Gap.Progression.Right
open Finset Classical
open JointCRT Extract ShiftTest Bands
noncomputable section
open Bare

def Clean (S : Finset ℕ) (r : Tag) :=
  r.a < modulus S ∧ ∀ p ∈ S, good r.sites p r.a

theorem permitted {S P : Finset ℕ} {r : Tag} {a : ℕ}
    (pr : ∀ p ∈ S ∪ P, Nat.Prime p) (tag : Clean S r)
    (m : a ∈ relevant S P r) :
    a%modulus S = r.a ∧ ∀ p ∈ S ∪ P, good r.sites p (a%p) := by
  have spec := (mem_filter.mp m).2
  have base (p) (h : p ∈ S) : a ≡ r.a [MOD p] := by
    have v := spec p (mem_union_left P h)
    rw [takeAt,ite_eq_left h] at v
    exact mem_singleton.mp v
  refine ⟨(show a%modulus S = r.a%modulus S from merge
    (fun p h => pr _ (mem_union_left _ h)) base).trans (Nat.mod_eq_of_lt tag.1),?_⟩
  intro p h
  by_cases v : p ∈ S
  · intro i hi d
    have eq : a%p ≡ r.a [MOD p] := (show a%p ≡ a [MOD p] from Nat.mod_mod ..).trans (base p v)
    exact tag.2 p v i hi (Nat.modEq_zero_iff_dvd.mp ((eq.add_right _).symm.trans d.modEq_zero_nat))
  have t := spec p h
  rw [takeAt,ite_eq_right v] at t
  exact (mem_filter.mp t).2

theorem count_tags {S P : Finset ℕ} {R : List Tag} (dis : Disjoint S P)
    (pr : ∀ p ∈ S ∪ P, Nat.Prime p) (ok : ∀ r ∈ R, Clean S r)
    (diff : (R.map Tag.a).Nodup) : total P R ≤ (represented S P R).card := by
  induction R with
  | nil => simp [total]
  | cons r R ih =>
    have ht := ok r (List.mem_cons_self ..)
    have rest (s) (h : s ∈ R) := ok s (List.mem_cons_of_mem _ h)
    rw [List.map_cons,List.nodup_cons] at diff
    have dj : Disjoint (relevant S P r) (represented S P R) := by
      apply disjoint_left.mpr
      intro a ha ma
      obtain ⟨s,ms,h⟩ := origin ma
      have eq := (permitted pr (rest s ms) h).1.symm.trans (permitted pr ht ha).1
      exact diff.1 (List.mem_map.mpr ⟨s,ms,eq⟩)
    have u : (∏ p ∈ P, vacant r p) ≤ (relevant S P r).card := by
      apply le_trans _ (quantity r dis pr)
      exact prod_le_prod₀ (fun _ _ => Nat.zero_le _) (fun p m => vacancies r (pr p (mem_union_right _ m)))
    rw [represented,card_union_of_disjoint dj,total,List.map_cons,List.sum_cons]
    exact Nat.add_le_add u (ih rest diff.2)

def side : Finset ℕ := {17,19,23,29,31,73}
def mods := small ∪ side
def fixedPrimes : Finset ℕ := {2,3,13}

theorem coprime_set : Disjoint small side := by
  rw [Finset.disjoint_left]
  exact fun p h => (show ∀ q ∈ small, q ∉ side by decide +kernel) p h

theorem pr : ∀ p ∈ mods, Nat.Prime p := by decide +kernel
theorem inc : ∀ p ∈ range 35, Nat.Prime p → p ∈ mods := by decide +kernel
theorem low : ∀ p ∈ mods, p ≤ 73 := by decide +kernel
theorem bigM : modulus mods = 14640915779490 := by decide +kernel

def Verified (r : Tag) :=
  Clean small r ∧ r.sites.card = 33 ∧ (∀ u ∈ r.sites, u ≤ 154) ∧
    ∀ p ∈ fixedPrimes, ¬p ∣ r.a

theorem start_facts {r : Tag} {a : ℕ} (ok : Verified r) (m : a ∈ relevant small side r) :
    a < modulus mods ∧ (∀ p ∈ mods, good r.sites p a) ∧ (∀ p ∈ fixedPrimes, ¬p ∣ a) := by
  obtain ⟨q,u⟩ := permitted (S := small) (P := side) pr ok.1 m
  refine ⟨mem_range.mp (mem_filter.mp m).1,?_,?_⟩
  · intro p h j hj v
    exact u p h j hj (Nat.modEq_zero_iff_dvd.mp
      (((show a%p ≡ a [MOD p] from Nat.mod_mod ..).add_right j).trans v.modEq_zero_nat))
  intro p h d
  apply ok.2.2.2 p h
  have hp : p ∣ modulus small :=
    (show ∀ q ∈ fixedPrimes, q ∣ modulus small by decide +kernel) p h
  rw [← q]
  exact Nat.dvd_mod_iff hp |>.mpr d

#print axioms start_facts
#print axioms count_tags

end
end PrimeWindows.Gap.Progression.Right
