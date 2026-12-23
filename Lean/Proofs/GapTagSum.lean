module
public import GapCRTCounts

@[expose] public section


/-! Count exactly once when two proposed starts have different smaller
residues. The lower count per prime includes all coincidences of marks
modulo that prime. -/
namespace PrimeWindows.Gap.Progression
open Finset Classical
noncomputable section

namespace JointCRT
open Bare

def vacant (r : Tag) (p : ℕ) : ℕ := p - (r.sites.image (fun i => i%p)).card

theorem vacancies (r : Tag) {p : ℕ} (hp : p.Prime) :
    vacant r p ≤ (choices r.sites p).card := by
  let v := r.sites.image fun i => i%p
  let f := fun h : ℕ => (p-h)%p
  have sub : range p ⊆ choices r.sites p ∪ v.image f := by
    intro a ha
    by_cases ok : good r.sites p a
    · exact mem_union_left _ (mem_filter.mpr ⟨ha,ok⟩)
    unfold good at ok
    push Not at ok
    obtain ⟨h,m,d⟩ := ok
    have l := Nat.mod_lt h hp.pos
    have eq : p-h%p+h ≡ p [MOD p] := by
      have e : h ≡ h%p [MOD p] := (Nat.mod_mod _ _).symm
      exact (e.add_left _).trans (by rw [Nat.sub_add_cancel l.le])
    have p1 : p-h%p+h ≡ a+h [MOD p] :=
      eq.trans (Nat.modulus_modEq_zero.trans d.modEq_zero_nat.symm)
    have res : (p-h%p)%p = a%p := Nat.ModEq.add_right_cancel' h p1
    exact mem_union_right _ (mem_image.mpr ⟨h%p,mem_image.mpr ⟨h,m,rfl⟩,
      res.trans (Nat.mod_eq_of_lt (mem_range.mp ha))⟩)
  have k := ((card_le_card sub).trans (card_union_le ..)).trans
    (Nat.add_le_add_left card_image_le _)
  rw [card_range] at k
  exact Nat.sub_le_iff_le_add.mpr k

def total (P : Finset ℕ) (R : List Tag) :=
  (R.map (fun r => ∏ p ∈ P, vacant r p)).sum

def represented (S P : Finset ℕ) : List Tag → Finset ℕ
  | [] => ∅
  | r :: R => relevant S P r ∪ represented S P R

theorem origin {S P : Finset ℕ} {R : List Tag} {a : ℕ} (h : a ∈ represented S P R) :
    ∃ r ∈ R, a ∈ relevant S P r := by
  induction R with
  | nil => simp [represented] at h
  | cons r R ih =>
    rcases mem_union.mp h with m|m
    · exact ⟨r,List.mem_cons_self ..,m⟩
    obtain ⟨s,t,u⟩ := ih m
    exact ⟨s,List.mem_cons_of_mem _ t,u⟩

theorem total_le {S P : Finset ℕ} {R : List Tag} (dis : Disjoint S P)
    (pr : ∀ p ∈ S ∪ P, Nat.Prime p) (ok : ∀ r ∈ R, goodTag S r)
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
      have eq := (member pr (rest s ms) h).1.symm.trans (member pr ht ha).1
      exact diff.1 (List.mem_map.mpr ⟨s,ms,eq⟩)
    have u : (∏ p ∈ P, vacant r p) ≤ (relevant S P r).card := by
      apply le_trans _ (quantity r dis pr)
      exact prod_le_prod₀ (fun _ _ => Nat.zero_le _) (fun p m => vacancies r (pr p (mem_union_right _ m)))
    rw [represented,card_union_of_disjoint dj,total,List.map_cons,List.sum_cons]
    exact Nat.add_le_add u (ih rest diff.2)

theorem together (src : LocalScores) (no : ¬RecursWithin 154) {m : ℕ} (pos : 0 < m)
    {S P : Finset ℕ} {R : List Tag} (dis : Disjoint S P)
    (pr : ∀ p ∈ S ∪ P, Nat.Prime p) (ok : ∀ r ∈ R, goodTag S r)
    (diff : (R.map Tag.a).Nodup) :
    ∃ k, ∀ x ≥ k, total P R ≤ ((starts m x).image (fun n => n%modulus (S ∪ P))).card := by
  have lt (a) (ma : a ∈ represented S P R) : a < modulus (S ∪ P) := by
    obtain ⟨r,_,h⟩ := origin ma
    exact mem_range.mp (mem_filter.mp h).1
  have all (a) (ma : a ∈ represented S P R) : Frequent m (modulus (S ∪ P)) a := by
    obtain ⟨r,mr,h⟩ := origin ma
    exact realize_tag src no pos pr (ok r mr) h
  obtain ⟨k,h⟩ := at_once pos _ _ lt all
  exact ⟨k,fun x hx => (total_le dis pr ok diff).trans (card_le_card (h x hx))⟩

#print axioms total_le
#print axioms together
end JointCRT

end
end PrimeWindows.Gap.Progression
