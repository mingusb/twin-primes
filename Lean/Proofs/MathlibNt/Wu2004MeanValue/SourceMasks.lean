module
public import MathlibNt.Wu2004MeanValue.ActualAP

@[expose] public section


/-! Exact source splitting. The split exponent need not equal the final
modulus-level exponent subsequently chosen by the small-source theorem. -/

namespace Wu2004MeanValue

open Classical Finset
open scoped BigOperators

noncomputable section

def sourceMask (S : Finset ℕ) (f : ℕ → ℝ) (m : ℕ) : ℝ :=
  if m ∈ S then f m else 0

theorem abs_sourceMask_le (S : Finset ℕ) (f : ℕ → ℝ) (F : ℝ)
    (hF : 0 ≤ F) (hf : ∀ m ∈ S, |f m| ≤ F) (m : ℕ) :
    |sourceMask S f m| ≤ F := by
  by_cases hm : m ∈ S
  · simpa only [sourceMask, if_pos hm] using hf m hm
  · simpa only [sourceMask, if_neg hm, abs_zero] using hF



theorem ceil_log_source_cutoff (x b : ℝ) (hlog : 2 ≤ Real.log x) (hb : 0 ≤ b) :
    Real.log x ^ (2 * b) ≤ (⌈Real.log x ^ (2 * b)⌉₊ : ℝ) ∧
      (⌈Real.log x ^ (2 * b)⌉₊ : ℝ) ≤ Real.log x ^ (2 * b + 1) := by
  have hlog0 : 0 < Real.log x := by linarith
  have hpow1 : 1 ≤ Real.log x ^ (2 * b) :=
    Real.one_le_rpow (by linarith) (by positivity)
  constructor
  · exact Nat.le_ceil _
  · calc
      _ ≤ Real.log x ^ (2 * b) + 1 := (Nat.ceil_lt_add_one (by positivity)).le
      _ ≤ 2 * Real.log x ^ (2 * b) := by linarith
      _ ≤ Real.log x ^ (2 * b) * Real.log x := by nlinarith
      _ = _ := by rw [Real.rpow_add hlog0, Real.rpow_one]


end
end Wu2004MeanValue