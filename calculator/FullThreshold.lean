import FullCoordinates

namespace PrimeWindows.Gap.Frequency
open Finset Classical Filter Bare Guard Flanks Progression Extract RootBasis
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 9000

open Localize Erase Form Real
namespace FullRoots
variable {H : Finset ℕ} {x p : ℕ} {w z : ℕ → Site H} {i j : ℕ}

/-- Fix the smooth test before choosing any of the table entries. -/
def fixedTest := Classical.choose narrow_exists
theorem fixedNarrow : Narrow fixedTest := Classical.choose_spec narrow_exists

/-- Every occurrence of p here is inside defined finite sums.
Neither structural regularity nor the frequency conclusion is an input. -/
def Signal (H : Finset ℕ) :=
  ∃ v : Table, ∃ o : ℕ → Other, ∃ η : ℝ, 0 < η ∧
    ∃ᶠ x in atTop, η < gain fixedTest (data H v o x) (cheaper (data H v o x))

theorem one_pattern (a : H.card=34) (adm : Admissible H) (h : Signal H) :
    Meets Follows H := by
  obtain ⟨v,o,e,p,t⟩ := h
  exact from_net fixedNarrow a adm (outer_valid H v o) ⟨e,p,t⟩

theorem frequency (h : ∀ H : Finset ℕ, H.card=34 → Admissible H → Signal H) :
    Differences.Rows Follows ∧ Differences.Rows After := by
  apply threshold
  intro H c a
  obtain ⟨v,o,e,p,t⟩ := h H c a
  exact ⟨fixedTest,data H v o,fixedNarrow,outer_valid H v o,e,p,t⟩

theorem via_means (h : ∀ H : Finset ℕ, H.card=34 → Admissible H →
    ∃ v : Table, ∃ o : ℕ → Other, Primary fixedTest (data H v o)) :
    Differences.Rows Follows ∧ Differences.Rows After := by
  apply frequency
  intro H c a
  obtain ⟨v,o,t⟩ := h H c a
  exact ⟨v,o,from_primary a t⟩

theorem via_joint (h : ∀ H : Finset ℕ, H.card=34 → Admissible H →
    ∃ v : Table, ∃ o : ℕ → Other, Common fixedTest (data H v o)) :
    Differences.Rows Follows ∧ Differences.Rows After := by
  apply shared_rows
  intro H c a
  obtain ⟨v,o,t⟩ := h H c a
  exact ⟨fixedTest,data H v o,fixedNarrow,t,outer_valid H v o⟩

#print axioms frequency
#print axioms via_means
#print axioms via_joint

end FullRoots
end
end PrimeWindows.Gap.Frequency
