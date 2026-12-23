import GapSixWidth
import GapIsolation

/-! Retain the previous diameter-1200 pattern as a separate
constraint. Both lists can be imposed on the same interval. -/
namespace PrimeWindows.Gap.Progression.Smooth
open Finset Classical
noncomputable section

def tight41 : Finset ℕ := [0,120,180,240,300,330,360,384,390,400,420,432,450,456,460,492,504,510,520,540,552,570,576,580,600,624,630,640,660,720,780,840,960,1080].toFinset

set_option maxHeartbeats 3800000 in
set_option maxRecDepth 4096 in
theorem better41 : Shape 41 1080 tight41 :=
  ⟨by decide +kernel,lift_check _ (by decide +kernel),by decide +kernel,by decide +kernel⟩

theorem small41 (src : DHL 34) : ∃ d ≤ 1080, Regular 41 d ∧ Pair d :=
  pairs src ⟨_,better41⟩

theorem isolated41 (src : LocalScores) : ∃ d ≤ 1080, Regular 41 d ∧ Extract.After d :=
  Extract.smooth_after src ⟨_,better41⟩

#print axioms better41
#print axioms small41
#print axioms isolated41

end
end PrimeWindows.Gap.Progression.Smooth
