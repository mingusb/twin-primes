import SharpRows
import PairPrice

namespace Calculator.SharpRows

noncomputable def upperT : ℝ := 3.185801583783774282
noncomputable def lowerA : ℝ := 0.35310448789840

noncomputable section
theorem values : 0.33834681 < headroom 10 upperT lowerA ∧
    headroom 10 upperT lowerA < 0.33834682 ∧
    -0.01406903 < headroom 9 upperT lowerA ∧ headroom 9 upperT lowerA < -0.01406902 := by
  norm_num [headroom,upperT,lowerA]

theorem initial (m : ℕ) :
    0 < headroom m upperT lowerA ↔ 10 ≤ m := by
  unfold headroom upperT lowerA
  constructor
  · intro h
    by_contra! hn
    have e : (m:ℝ) ≤ 9 := by exact_mod_cast (show m ≤ 9 by omega)
    linarith only [e,h]
  · intro h
    have e : (10:ℝ) ≤ m := by exact_mod_cast h
    linarith only [e]

theorem first_tick (i : ℕ) :
    0 < headroom 9 (upperT-i*0.0005) lowerA ↔ 29 ≤ i := by
  unfold headroom upperT lowerA
  constructor
  · intro h
    by_contra! hn
    have e : (i:ℝ) ≤ 28 := by exact_mod_cast (show i ≤ 28 by omega)
    linarith only [e,h]
  · intro h
    have e : (29:ℝ) ≤ i := by exact_mod_cast h
    linarith only [e]

#print axioms initial
#print axioms first_tick
