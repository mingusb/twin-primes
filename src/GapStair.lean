import GapSix

/-! A lower bound on the number of recurring consecutive gaps in every
listed prefix in the absence of a recurring gap of size at most 154.
No minimality assertion about the cutoffs is needed. -/
namespace PrimeWindows.Gap
open Finset Classical

theorem through156 (h : DHL 34) :
    RecursWithin 154 ∨ 0 < (spectrum 156).card := by
  let rows := [[156]]
  have valid : ∀ r ∈ rows, Witness 156 r := by
    intro r hr
    simp only [rows,List.mem_cons,List.not_mem_nil,or_false] at hr
    subst r
    exact narrowWitness fiveBy186Row1 (by decide)
  exact spectrum_test (by decide) valid (by decide +kernel) h

theorem through162 (h : DHL 34) :
    RecursWithin 154 ∨ 1 < (spectrum 162).card := by
  let rows := [[156],[158,162]]
  have valid : ∀ r ∈ rows, Witness 162 r := by
    intro r hr
    simp only [rows,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl
    · exact narrowWitness fiveBy186Row1 (by decide)
    · exact narrowWitness fiveBy186Row2 (by decide)
  exact spectrum_test (by decide) valid (by decide +kernel) h

theorem through174 (h : DHL 34) :
    RecursWithin 154 ∨ 2 < (spectrum 174).card := by
  let rows := [[156],[160,162],[158,164,168,174]]
  have valid : ∀ r ∈ rows, Witness 174 r := by
    intro r hr
    simp only [rows,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl
    · exact narrowWitness fiveBy186Row1 (by decide)
    · exact narrowWitness fiveBy186Row3 (by decide)
    · exact narrowWitness fiveBy186Row4 (by decide)
  exact spectrum_test (by decide) valid (by decide +kernel) h

theorem through184 (h : DHL 34) :
    RecursWithin 154 ∨ 3 < (spectrum 184).card := by
  let rows := [[156],[158,162],[160,166,172,178,184],[164,168,170,174,176,180]]
  have valid : ∀ r ∈ rows, Witness 184 r := by
    intro r hr
    simp only [rows,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl
    · exact narrowWitness fiveBy186Row1 (by decide)
    · exact narrowWitness fiveBy186Row2 (by decide)
    · exact narrowWitness fiveBy186Row6 (by decide)
    · exact narrowWitness fiveBy186Row9 (by decide)
  exact spectrum_test (by decide) valid (by decide +kernel) h

def SpectrumProfile : Prop :=
  1 ≤ (spectrum 156).card ∧ 2 ≤ (spectrum 162).card ∧
  3 ≤ (spectrum 174).card ∧ 4 ≤ (spectrum 184).card ∧
  5 ≤ (spectrum 186).card ∧ 6 ≤ (spectrum 208).card

theorem requiredProfile (h : DHL 34) (no : ¬ RecursWithin 154) :
    SpectrumProfile :=
  ⟨(through156 h).resolve_left no,(through162 h).resolve_left no,
   (through174 h).resolve_left no,(through184 h).resolve_left no,
   (fiveBy186 h).resolve_left no,(sixBy208 h).resolve_left no⟩

theorem recover_from_profile (h : DHL 34) (bad : ¬ SpectrumProfile) :
    RecursWithin 154 := by
  by_contra no
  exact bad (requiredProfile h no)

theorem either162 (h : DHL 34) (no : ¬ RecursWithin 154) :
    OftenGap 162 ∨ OftenGap 158 ∧ OftenGap 160 := by
  by_cases yes : OftenGap 162
  · exact .inl yes
  right
  obtain ⟨i,hi,ci⟩ := explains_of_witness (by decide) fiveBy186Row2 h no
  obtain ⟨j,hj,cj⟩ := explains_of_witness (by decide) fiveBy186Row3 h no
  have pi := (mem_filter.mp ci).2
  have pj := (mem_filter.mp cj).2
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi hj
  rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;> tauto

#print axioms requiredProfile
#print axioms recover_from_profile
#print axioms either162
end PrimeWindows.Gap
