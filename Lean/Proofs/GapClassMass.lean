module
public import GapClassBudget

@[expose] public section


/-! Price an actual occurrence by the largest weight that can fall on
one start. Zero-hit translates increase what must be paid. -/
namespace PrimeWindows.Gap.Progression
open Finset Classical
noncomputable section


theorem two_or_less {b n : ℕ} {H : Finset ℕ}
    (fit : Fit H) (late : b < n)
    (apart : ∀ p q, b < p → p < q → p.Prime → q.Prime → 156 ≤ q-p) :
    (hits H n).card ≤ 2 := by
  by_cases many : 1 < (hits H n).card
  · have g := endpoints fit apart late many
    have sub : hits H n ⊆ {0,156} := by
      intro i hi
      obtain ⟨m,v⟩ := mem_filter.mp hi
      have high := (fit.2.2 i m).1
      simp only [mem_insert,mem_singleton]
      by_cases l : i = 0
      · exact Or.inl l
      have lo := apart n (n+i) late (by omega) g.1 v
      omega
    exact (card_le_card sub).trans card_le_two
  omega



#print axioms two_or_less

end
end PrimeWindows.Gap.Progression
