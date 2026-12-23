import SevenCount
import OneProgression
import FullThreshold

namespace PrimeWindows.Gap
open Finset Extract Progression Classical
noncomputable section

theorem one_million (h : OneProgression.reported) :
    5565 ≤ Tally After 0 1000000 := by
  apply Modular.million_shifted
  apply OneProgression.capture (k:=34)
  intro H size adm
  obtain ⟨w,pos,win⟩ := h H size adm
  exact ⟨w,pos,lt_trans (by norm_num) win⟩

namespace Frequency.FullRoots

theorem many (h : ∀ H : Finset ℕ, H.card=34 → Admissible H → Signal H) :
    5565 ≤ Tally Flanks.Follows 0 1000000 ∧ 5565 ≤ Tally After 0 1000000 := by
  have w : Captures Flanks.Follows := fun H a adm => one_pattern a adm (h H a adm)
  refine ⟨Modular.million_shifted w,Modular.million_shifted ?_⟩
  intro H a adm
  obtain ⟨i,f,j,g,l,z⟩ := w H a adm
  exact ⟨i,f,j,g,l,after_rate z⟩

#print axioms many
#print axioms one_million
end Frequency.FullRoots
end
end PrimeWindows.Gap
