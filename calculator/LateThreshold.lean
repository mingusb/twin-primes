import LateWindow

namespace Calculator.LateWindow
open PrimeWindows PrimeWindows.Benchmark Filter Real Finset
noncomputable section
set_option maxHeartbeats 2200000


open SharpRows
theorem at_infinity {m : ℕ} {a c r : ℝ} (lo : 2 ≤ m)
    (top : CountLimit a) (supply : SmallPool c)
    (ha : 0 ≤ a) (hr : 0 ≤ r) (slack : r < room m a c) (few : Rejections m r) :
    PaperLib.Nat.TwinPrimeConjecture := by
  rw [TwinSpecification.unbounded]
  intro B
  obtain ⟨y,u,h⟩ := abundance lo top supply ha hr (le_refl 0) (by simpa using slack) few B
  rw [zero_mul,sub_pos] at h
  obtain ⟨p,hp,k⟩ := Benchmark.extract le_rfl le_rfl h
  exact ⟨p,u.trans k,(mem_filter.mp hp).2⟩

theorem thresholds :
    room 9 upperT lowerA = -0.007861192698174282 ∧
    room 10 upperT lowerA = 0.345243295200225718 := by
  norm_num [room,upperT,lowerA]

theorem least_decrement (i : ℕ) :
    0 < room 9 (upperT-i*0.0005) lowerA ↔ 16 ≤ i := by
  have e : room 9 (upperT-i*0.0005) lowerA = room 9 upperT lowerA + i*0.0005 := by
    unfold room; ring
  rw [e,thresholds.1]
  constructor
  · intro p
    by_contra! h
    have z : (i:ℝ) ≤ 15 := by exact_mod_cast (show i ≤ 15 by omega)
    linarith
  · intro h
    have z : (16:ℝ) ≤ i := by exact_mod_cast h
    linarith

theorem first_late (m : ℕ) : 0 < room m upperT lowerA ↔ 10 ≤ m := by
  unfold room upperT lowerA
  constructor
  · intro p
    by_contra! h
    have z : (m:ℝ) ≤ 9 := by exact_mod_cast (show m ≤ 9 by omega)
    linarith
  · intro h
    have z : (10:ℝ) ≤ m := by exact_mod_cast h
    linarith

#print axioms at_infinity
#print axioms thresholds
#print axioms least_decrement
#print axioms first_late
