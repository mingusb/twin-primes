module
public import SwitchBoth

@[expose] public section


namespace Calculator.Switching
open PrimeWindows PrimeWindows.Benchmark PrimeWindows.Triple PrimeWindows.TwinBins
open Finset Classical Real Filter
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 5000

variable {x n r s q : ℕ} {L : List ℝ} {z u v : ℝ}

open SharedWindow


theorem joint (u v r : ℝ) :
    r < LateWindow.room 9 (base20-u) (keptRate+v) ↔
    0.006080047329501282+r < u+9*v := by
  unfold LateWindow.room base20 keptRate
  constructor <;> intro h <;> linarith




#print axioms joint
end
end Calculator.Switching
