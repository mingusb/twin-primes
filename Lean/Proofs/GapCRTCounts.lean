module
public import GapJointCRT

@[expose] public section


/-! Count a collection of disjoint classes. Two different patterns
cannot claim the same start if their small-prime tags differ. -/
namespace PrimeWindows.Gap.Progression
open Finset Classical
noncomputable section

namespace JointCRT
open Bare

theorem merge {n a : ℕ} {Q : Finset ℕ}
    (pr : ∀ q ∈ Q, Nat.Prime q) (ok : ∀ q ∈ Q, n ≡ a [MOD q]) :
    n ≡ a [MOD modulus Q] := by
  induction Q using Finset.induction_on with
  | empty => simp [modulus,Nat.ModEq,Nat.mod_one]
  | @insert p Q ne ih =>
    have hp := pr p (mem_insert_self ..)
    have other (q) (h : q ∈ Q) := pr q (mem_insert_of_mem h)
    have pair : p.Coprime (modulus Q) :=
      Nat.coprime_prod_right_iff.mpr fun q m => (Nat.coprime_primes hp (other q m)).mpr
        (by intro e; subst q; exact ne m)
    rw [show modulus (insert p Q) = p*modulus Q from prod_insert ne]
    exact (Nat.modEq_and_modEq_iff_modEq_mul pair).mp ⟨ok p (mem_insert_self ..),
      ih other (fun q m => ok _ (mem_insert_of_mem m))⟩

structure Tag where
  a : ℕ
  sites : Finset ℕ

def goodTag (S : Finset ℕ) (r : Tag) :=
  r.a < modulus S ∧ Fit r.sites ∧ ∀ p ∈ S, good r.sites p r.a

def takeAt (S : Finset ℕ) (r : Tag) (p : ℕ) : Finset ℕ :=
  if p ∈ S then {r.a%p} else choices r.sites p

def relevant (S P : Finset ℕ) (r : Tag) := shifts (S ∪ P) (takeAt S r)

theorem member {S P : Finset ℕ} {r : Tag} {a : ℕ}
    (pr : ∀ p ∈ S ∪ P, Nat.Prime p) (tag : goodTag S r)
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
    exact tag.2.2 p v i hi (Nat.modEq_zero_iff_dvd.mp ((eq.add_right _).symm.trans d.modEq_zero_nat))
  have t := spec p h
  rw [takeAt,ite_eq_right v] at t
  exact (mem_filter.mp t).2

theorem realize_tag (src : LocalScores) (no : ¬RecursWithin 154)
    {m : ℕ} (pos : 0 < m) {S P : Finset ℕ} {r : Tag} {a : ℕ}
    (pr : ∀ p ∈ S ∪ P, Nat.Prime p) (tag : goodTag S r)
    (h : a ∈ relevant S P r) : Frequent m (modulus (S ∪ P)) a := by
  obtain ⟨b,hb⟩ := realize src no tag.2.1 pos pr (fun p => a%p) (member pr tag h).2
  refine ⟨b,fun x hx => ?_⟩
  obtain ⟨n,hn,t⟩ := hb x hx
  have w := (mem_filter.mp hn).2
  exact ⟨n,w.1,merge pr (fun p hp => (t p hp).trans (show a%p ≡ a [MOD p] from Nat.mod_mod ..)),w.2⟩

theorem quantity {S P : Finset ℕ} (r : Tag) (dis : Disjoint S P)
    (pr : ∀ p ∈ S ∪ P, Nat.Prime p) :
    (∏ p ∈ P, (choices r.sites p).card) ≤ (relevant S P r).card := by
  have sub (p) (m : p ∈ S ∪ P) : takeAt S r p ⊆ range p := by
    unfold takeAt
    split
    · exact singleton_subset_iff.mpr (mem_range.mpr (Nat.mod_lt _ (pr _ m).pos))
    exact filter_subset _ _
  apply le_trans _ (independent_choices pr sub)
  rw [prod_union dis]
  have b : (∏ p ∈ S, (takeAt S r p).card) = 1 :=
    prod_eq_one fun p m => by simp [takeAt,m]
  rw [b,one_mul]
  exact le_of_eq (prod_congr rfl fun p m => by rw [takeAt,ite_eq_right (disjoint_left.mp dis.symm m)])

#print axioms realize_tag
#print axioms quantity
end JointCRT

end
end PrimeWindows.Gap.Progression
