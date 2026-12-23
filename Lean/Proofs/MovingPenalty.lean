module
public import MovingCount

@[expose] public section


/-! Compare against the observed number of twin starts in the same
interval, even when that cardinality is zero. The constants here are
sufficient for failure. They are not claimed to be sharp. -/
namespace GapTwo.Moving
open Strip Filter Real
noncomputable section

theorem positive {X : ℕ} (x : 1 < X) : 0 < forecast X := by
  have c := positive_c₂
  have l := Real.log_pos (by exact_mod_cast x : 1 < (X:ℝ))
  have p : 0 < (X:ℝ) := by linarith only [show 1 < (X:ℝ) by exact_mod_cast x]
  unfold forecast; positivity








end
end GapTwo.Moving
