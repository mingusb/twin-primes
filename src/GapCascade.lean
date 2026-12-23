import GapFive

/-! All tests refer to consecutive prime gaps themselves. Enlarge a
diameter, discard nonrecurring sizes and combine restrictions before
bounding how many different sizes must remain. -/
namespace PrimeWindows.Gap
open Finset Classical

theorem widenWitness {D E : ℕ} (le : D ≤ E) {r : List ℕ} (h : Witness D r) :
    Witness E r := by
  obtain ⟨s,c,a,p⟩ := h
  exact ⟨s,c,a,fun i hi j hj g => ⟨(p i hi j hj g).1.trans le,(p i hi j hj g).2⟩⟩

theorem narrowWitness {D E : ℕ} {r : List ℕ} (h : Witness D r)
    (small : ∀ d ∈ r, d ≤ E) : Witness E r := by
  obtain ⟨s,c,a,p⟩ := h
  refine ⟨s,c,a,fun i hi j hj g => ?_⟩
  have m := (p i hi j hj g).2
  exact ⟨small _ m,m⟩

theorem spectrum_increases {D E : ℕ} (le : D ≤ E) :
    spectrum D ⊆ spectrum E := by
  intro d h
  obtain ⟨m,f⟩ := mem_filter.mp h
  obtain ⟨i,j⟩ := mem_Icc.mp m
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨i,j.trans le⟩,f⟩

theorem coverage_of_rows {D : ℕ} (small : D < 312)
    {rows : List (List ℕ)} (cert : ∀ r ∈ rows, Witness D r)
    (input : DHL 34) (no : ¬ RecursWithin 154) :
    ∀ r ∈ rows, Explains (spectrum D) r :=
  fun _ h => explains_of_witness small (cert _ h) input no

theorem spectrum_eliminate {D k : ℕ} (small : D < 312)
    {rows : List (List ℕ)} (cert : ∀ r ∈ rows, Witness D r)
    {exclude : Finset ℕ} (out : ∀ d ∈ exclude, ¬ OftenGap d)
    (test : rulesOut k (rows.map fun r => r.filter fun d => decide (d ∉ exclude)) = true)
    (input : DHL 34) : RecursWithin 154 ∨ k < (spectrum D).card := by
  by_cases h : RecursWithin 154
  · exact .inl h
  right
  apply rulesOut_sound test
  intro a ha
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp ha
  obtain ⟨d,m,p⟩ := coverage_of_rows small cert input h r hr
  have keep : d ∉ exclude := fun hd => out d hd (mem_filter.mp p).2
  exact ⟨d,List.mem_filter.mpr ⟨m,decide_eq_true keep⟩,p⟩

theorem recover154 {D k : ℕ} (small : D < 312)
    {rows : List (List ℕ)} (cert : ∀ r ∈ rows, Witness D r)
    {exclude : Finset ℕ} (out : ∀ d ∈ exclude, ¬ OftenGap d)
    (test : rulesOut k (rows.map fun r => r.filter fun d => decide (d ∉ exclude)) = true)
    (input : DHL 34) (cap : (spectrum D).card ≤ k) : RecursWithin 154 :=
  (spectrum_eliminate small cert out test input).resolve_right cap.not_gt

#print axioms widenWitness
#print axioms narrowWitness
#print axioms spectrum_increases
#print axioms spectrum_eliminate
#print axioms recover154
end PrimeWindows.Gap
