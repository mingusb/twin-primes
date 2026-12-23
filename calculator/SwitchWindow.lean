import SwitchBoth

namespace Calculator.Switching
open PrimeWindows PrimeWindows.Benchmark PrimeWindows.Triple PrimeWindows.TwinBins
open Finset Classical Real Filter
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 5000

variable {x n r s q : ℕ} {L : List ℝ} {z u v : ℝ}

open SharedWindow

theorem margin : LateWindow.room 9 base20 keptRate = -0.006080047329501282 ∧
    LateWindow.room 10 base20 keptRate = 0.347157010943195718 := by
  norm_num [LateWindow.room,base20,keptRate]

theorem joint (u v r : ℝ) :
    r < LateWindow.room 9 (base20-u) (keptRate+v) ↔
    0.006080047329501282+r < u+9*v := by
  unfold LateWindow.room base20 keptRate
  constructor <;> intro h <;> linarith

theorem ticks (i : ℕ) :
    0 < LateWindow.room 9 (base20-i*0.0005) keptRate ↔ 13 ≤ i := by
  unfold LateWindow.room base20 keptRate
  constructor
  · intro h
    by_contra! hn
    have e : (i:ℝ) ≤ 12 := by exact_mod_cast (show i ≤ 12 by omega)
    linarith
  · intro h
    have e : (13:ℝ) ≤ i := by exact_mod_cast h
    linarith

theorem finite_ticks (i : ℕ) :
    0 < headroom 9 (base20-i*0.0005) keptRate ↔ 25 ≤ i := by
  unfold headroom base20 keptRate
  constructor
  · intro h
    by_contra! hn
    have e : (i:ℝ) ≤ 24 := by exact_mod_cast (show i ≤ 24 by omega)
    linarith
  · intro h
    have e : (25:ℝ) ≤ i := by exact_mod_cast h
    linarith


#print axioms margin
#print axioms ticks
#print axioms finite_ticks
#print axioms joint
end
end Calculator.Switching
