import CertifiedSignals

namespace Calculator.BenchSignals
noncomputable section
set_option maxHeartbeats 1800000

/-- Exact integer cut points of the two *tests*. Failure of a test does
not say whether any actual reciprocal sum meets its target. -/
theorem lower_cuts (n : ℕ) :
    (1.84180169704896 < lowerDrift 1.834700669441 (chargeDrift n n) ↔ n ≤ 2850) ∧
    (1.84180169704896 < lowerDrift 1.834700669441 (chargeDrift n 0) ↔ n ≤ 4564) ∧
    (1.84180169704896 < lowerDrift 1.83470066944120276 (chargeDrift n n) ↔ n ≤ 88801) ∧
    (1.84180169704896 < lowerDrift 1.83470066944120276 (chargeDrift n 0) ↔ n ≤ 142215) := by
  unfold lowerDrift chargeDrift
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals
    constructor
    · intro h
      by_contra! u
      have v := Nat.succ_le_of_lt u
      have w := Nat.cast_le (α:=ℝ) |>.mpr v
      push_cast at w
      linarith only [w,h]
    · intro h
      have w := Nat.cast_le (α:=ℝ) |>.mpr h
      push_cast at w
      linarith only [w]

theorem upper_cuts (a b : ℕ) :
    (upperDrift 1.834700669442 0.2344526767 a b < 2.0760116452 ↔ 10*a+b ≤ 1485526895) ∧
    (upperDrift 1.834700669442 0.2344526767 a b < 2.07601164223 ↔ 10*a+b ≤ 526895) := by
  unfold upperDrift
  constructor
  all_goals
    constructor
    · intro h
      by_contra! u
      have v := Nat.succ_le_of_lt u
      have w := Nat.cast_le (α:=ℝ) |>.mpr v
      push_cast at w
      linarith only [w,h,Nat.cast_nonneg (α:=ℝ) a]
    · intro h
      have w := Nat.cast_le (α:=ℝ) |>.mpr h
      push_cast at w
      linarith only [w,Nat.cast_nonneg (α:=ℝ) b]

#print axioms lower_cuts
#print axioms upper_cuts
end
end Calculator.BenchSignals
