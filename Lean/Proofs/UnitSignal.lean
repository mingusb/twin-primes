module
public import QuarterTurn

@[expose] public section


/-! Direct links between the complex signal, the two integer tests, and
the external twin prime statement. No sieve estimates are needed here. -/
namespace ShiftTest

theorem unit_signal (X : ℕ) : signal X 1 = (T X:ℝ) - D X := by
  simp [turn_identity]

theorem scaled_test (X : ℕ) : D X < (X+1) * T X ↔ 0 < signal X (radius X) := by
  rw [exact_sign]
  constructor
  · intro h
    by_contra! u
    rw [show T X = 0 by omega, mul_zero] at h
    omega
  · intro h
    exact (Nat.lt_succ_of_le (triple_le X)).trans_le
      (Nat.le_mul_of_pos_right _ h)

theorem unit_suffices (h : ∀ b : ℕ, ∃ X > b, 0 < signal X 1) :
    PaperLib.Nat.TwinPrimeConjecture := by
  apply turn_iff.mpr
  intro b
  obtain ⟨X,hb,v⟩ := h b
  rw [unit_signal, sub_pos, Nat.cast_lt] at v
  exact ⟨X,hb,(exact_sign X).mpr ((Nat.zero_le _).trans_lt v)⟩

#print axioms scaled_test
#print axioms unit_suffices
end ShiftTest
