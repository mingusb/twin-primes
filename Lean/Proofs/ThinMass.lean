module
public import ThinDensity

@[expose] public section


/-! The tilted sum of the number of panel hits, at discount 1/log log X,
is bounded by a constant times the twin-prime forecast. -/
namespace GapTwo.Thin
open Strip Strip.Survivor Strip.Survivor.Ordinary Filter Real Finset Classical
noncomputable section

def cutoff (e : ℝ) (X : ℕ) := (X:ℝ)^e
def panel (e : ℝ) (X : ℕ) := Barrier.head (cutoff e X)

variable {e : ℝ}

theorem kpos : 0 < Barrier.K :=
  mul_pos (mul_pos (by norm_num) positive_c₂) (exp_pos _)


theorem panel_good (e : ℝ) (X : ℕ) : Tail.Good (panel e X) :=
  good (by unfold cutoff;positivity)



end
end GapTwo.Thin
