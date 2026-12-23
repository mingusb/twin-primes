module
public import GapFive

@[expose] public section


/-! All tests refer to consecutive prime gaps themselves. Enlarge a
diameter, discard nonrecurring sizes and combine restrictions before
bounding how many different sizes must remain. -/
namespace PrimeWindows.Gap
open Finset Classical

theorem widenWitness {D E : ℕ} (le : D ≤ E) {r : List ℕ} (h : Witness D r) :
    Witness E r := by
  obtain ⟨s,c,a,p⟩ := h
  exact ⟨s,c,a,fun i hi j hj g => ⟨(p i hi j hj g).1.trans le,(p i hi j hj g).2⟩⟩






#print axioms widenWitness
end PrimeWindows.Gap
