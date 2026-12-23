import SevenRows
import LastRows
import TriadCount

namespace PrimeWindows.Gap.Extract.Modular
open Finset Progression Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 2800
open Frequency Frequency.FullRoots
/-- The counts also apply to nonconsecutive pairs. -/
theorem arbitrary (h : DHL 34) : 5596 ≤ Tally Smooth.Pair 0 1000000 :=
  Last.result (ordinary_capture h)

theorem from_average (h : ∀ H : Finset ℕ, H.card=34 → Admissible H →
    ∃ v : Table, ∃ o : ℕ → Other, Primary fixedTest (data H v o)) :
    5596 ≤ Tally Flanks.Follows 0 1000000 ∧ Differences.Rows Flanks.Follows := by
  have w : ∀ H : Finset ℕ, H.card=34 → Admissible H → Signal H := by
    intro H c a
    obtain ⟨v,o,t⟩ := h H c a
    exact ⟨v,o,from_primary a t⟩
  exact ⟨(last_many w).1,(frequency w).1⟩

#print axioms from_average
#print axioms arbitrary

end
end PrimeWindows.Gap.Extract.Modular
