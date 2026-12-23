module
public import GapPhases
public import GapClimb

@[expose] public section


/-! In every sufficiently late window, every fixed block of 105
even distances starting at 44 modulo 210 contributes at least
three different consecutive gaps if 154 fails. -/
namespace PrimeWindows.Gap.Progression
open Finset Classical
noncomputable section

namespace Mesh

open Multi SieveKit ShiftTransfer ShiftTest Benchmark

theorem capacity (src : LocalScores) (no : ¬RecursWithin 154)
    {m : ℕ} (pos : 0 < m) : Capacity m :=
  fun z => instances fullCover obliged src no z pos

theorem observed (src : LocalScores) (no : ¬RecursWithin 154)
    {m D : ℕ} (pos : 0 < m) (le : 208 ≤ D) :
    ∃ k, ∀ x ≥ k, need D ≤ (seen m x D).card :=
  count src no pos (capacity src no pos) le




#print axioms observed
end Mesh

end
end PrimeWindows.Gap.Progression
