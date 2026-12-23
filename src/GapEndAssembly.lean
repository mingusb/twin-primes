import GapEndCount

/-! Combine residue constraints for short and long gaps on one window.
The same fixed prime 73 has a different role on the two disjoint sets. -/
namespace PrimeWindows.Gap.Progression.Bands
open Finset Classical Multi SieveKit ShiftTransfer ShiftTest Benchmark
noncomputable section

theorem five (src : LocalScores) (no : ¬RecursWithin 154)
    {m : ℕ} (pos : 0 < m) :
    ∃ k, ∀ x ≥ k, 5 ≤ (seen m x 186).card := by
  obtain ⟨k,h⟩ := see_rows src no pos fiveBy186Valid
  exact ⟨k,fun x hx => rulesOut_sound fiveBy186Check (h x hx)⟩

theorem sizes_cost {m x D : ℕ} (pos : 0 < m) :
    (seen m x D).card ≤ (longer m x D).card+1 := by
  have u : seen m x D ⊆ insert 156 ((longer m x D).image Prod.snd) := by
    intro d hd
    obtain ⟨c,n,w,g⟩ := mem_filter.mp hd
    by_cases e : d = 156
    · exact mem_insert.mpr (.inl e)
    have l := (mem_Icc.mp c).1
    have t := w.1
    have v := (Nat.le_mul_of_pos_left _ pos).trans_lt w.2
    have b : n ∈ band x := mem_Ioc.mpr ⟨t,by omega⟩
    refine mem_insert.mpr (.inr (mem_image.mpr ⟨(n,d),mem_filter.mpr
      ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨b,c⟩,g⟩,w⟩,?_⟩,rfl⟩))
    exact lt_of_le_of_ne l (Ne.symm e)
  exact (card_le_card u).trans ((card_insert_le ..).trans (Nat.add_le_add_right card_image_le _))

theorem long_floor (src : LocalScores) (no : ¬RecursWithin 154)
    {m : ℕ} (pos : 0 < m) :
    ∃ k, ∀ x ≥ k, 249955 ≤ (longer m x 1000000).card := by
  obtain ⟨a,ha⟩ := five src no pos
  obtain ⟨b,hb⟩ := increments src no (by decide : Nat.Prime 73) pos
    186 (by decide) (by decide) 1000000 (by decide)
  refine ⟨a+b,fun x hx => ?_⟩
  have i : 4 ≤ (longer m x 186).card := by
    have v := (ha x (by omega)).trans (sizes_cost pos)
    omega
  exact (Nat.add_le_add_right i 249951).trans (hb x (by omega))

theorem simultaneous_count {m x D p : ℕ} (hi : 156 ≤ D) :
    ((starts m x).image (fun n => n%p)).card + (longer m x D).card ≤
      (inWindow m x D).card := by
  let U := (starts m x).image (fun n => (n,156))
  have sub : U ∪ longer m x D ⊆ inWindow m x D := by
    intro z hz
    rcases mem_union.mp hz with h|h
    · obtain ⟨n,hn,rfl⟩ := mem_image.mp h
      obtain ⟨l,w,g⟩ := mem_filter.mp hn
      exact mem_filter.mpr ⟨mem_filter.mpr
        ⟨mem_product.mpr ⟨l,mem_Icc.mpr ⟨le_rfl,hi⟩⟩,g⟩,w⟩
    exact (mem_filter.mp h).1
  have dis : Disjoint U (longer m x D) := by
    apply disjoint_left.mpr
    intro z hz h
    obtain ⟨n,_,rfl⟩ := mem_image.mp hz
    exact (lt_irrefl 156) (longer_facts h).1
  have b := card_le_card sub
  rw [card_union_of_disjoint dis] at b
  have size : U.card = (starts m x).card :=
    card_image_of_injective _ (fun _ _ e => congrArg Prod.fst e)
  rw [size] at b
  exact (Nat.add_le_add_right card_image_le _).trans b

open JointCRT
set_option maxHeartbeats 10000000
set_option maxRecDepth 16384

theorem classes : total {17,19,23,29,31,73} patterns = 75276 := by decide +kernel

theorem full (src : LocalScores) (no : ¬RecursWithin 154)
    {m : ℕ} (pos : 0 < m) :
    ∃ k, ∀ x ≥ k, 75276 ≤ ((starts m x).image (fun n => n%14640915779490)).card := by
  have h := JointCRT.together src no pos (S := small) (P := {17,19,23,29,31,73})
    (by decide +kernel) (by decide +kernel) all_fit distinct
  rwa [classes,show modulus (small ∪ {17,19,23,29,31,73}) = 14640915779490 by decide +kernel] at h

theorem blend (src : LocalScores) (no : ¬RecursWithin 154)
    {m p c : ℕ} (pos : 0 < m) (s : Ledger.Classes m p c) :
    ∃ k, ∀ x ≥ k, c+249955 ≤ (inWindow m x 1000000).card := by
  obtain ⟨a,ha⟩ := s
  obtain ⟨b,hb⟩ := long_floor src no pos
  refine ⟨a+b,fun x hx => ?_⟩
  exact (Nat.add_le_add (ha x (by omega)) (hb x (by omega))).trans
    (simultaneous_count (by decide))

theorem count31 (src : LocalScores) (no : ¬RecursWithin 154)
    {m : ℕ} (pos : 0 < m) :
    ∃ k, ∀ x ≥ k, 251791 ≤ (inWindow m x 1000000).card :=
  blend src no pos (p := 200560490130) (c := 1836) (fixed31 src no pos)

theorem count_all (src : LocalScores) (no : ¬RecursWithin 154)
    {m : ℕ} (pos : 0 < m) :
    ∃ k, ∀ x ≥ k, 325231 ≤ (inWindow m x 1000000).card :=
  blend src no pos (p := 14640915779490) (c := 75276) (full src no pos)

#print axioms sizes_cost
#print axioms long_floor
#print axioms count31
#print axioms count_all

end
end PrimeWindows.Gap.Progression.Bands
