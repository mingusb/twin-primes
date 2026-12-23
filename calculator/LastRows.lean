import LastCount
import OneProgression
import FullThreshold

namespace PrimeWindows.Gap
open Finset Extract Progression Classical
noncomputable section

theorem last_million (h : OneProgression.reported) :
    5596 ≤ Tally After 0 1000000 := by
  apply Modular.Last.result
  apply OneProgression.capture (k:=34)
  intro H size adm
  obtain ⟨w,pos,win⟩ := h H size adm
  exact ⟨w,pos,lt_trans (by norm_num) win⟩

namespace Frequency.FullRoots

theorem last_many (h : ∀ H : Finset ℕ, H.card=34 → Admissible H → Signal H) :
    5596 ≤ Tally Flanks.Follows 0 1000000 ∧ 5596 ≤ Tally After 0 1000000 := by
  have w : Captures Flanks.Follows := fun H a adm => one_pattern a adm (h H a adm)
  refine ⟨Modular.Last.result w,Modular.Last.result ?_⟩
  intro H a adm
  obtain ⟨i,f,j,g,l,z⟩ := w H a adm
  exact ⟨i,f,j,g,l,after_rate z⟩

#print axioms last_many
#print axioms last_million
end Frequency.FullRoots
end
end PrimeWindows.Gap
