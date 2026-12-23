module
public import MathlibNt.SieveTheory.Liu.Weights.LiuWeightPaperQ
public import Mathlib.NumberTheory.Harmonic.Bounds

@[expose] public section


/-! Elementary harmonic bounds for the finite Liu source weight. -/

open Finset
namespace MathlibNt.SieveTheory.LiuWeight
noncomputable section

/-- The finite harmonic sum, with the empty sum giving its value at zero. -/
noncomputable def liuHarmonic (x : ℕ) : ℝ :=
  ∑ m ∈ Finset.Icc 1 x, (m : ℝ)⁻¹

@[simp]
theorem liuHarmonic_zero : liuHarmonic 0 = 0 := by
  simp [liuHarmonic]

theorem liuHarmonic_eq_harmonic (m : ℕ) :
    liuHarmonic m = (harmonic m : ℝ) := by
  rw [liuHarmonic, harmonic_eq_sum_Icc, Rat.cast_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Rat.cast_inv, Rat.cast_natCast]

theorem log_add_one_le_liuHarmonic (m : ℕ) :
    Real.log (m + 1) ≤ liuHarmonic m := by
  rw [liuHarmonic_eq_harmonic]
  simpa only [Nat.cast_add, Nat.cast_one] using log_add_one_le_harmonic m

theorem liuHarmonic_le_one_add_log (m : ℕ) :
    liuHarmonic m ≤ 1 + Real.log m := by
  rw [liuHarmonic_eq_harmonic]
  exact harmonic_le_one_add_log m





end
end MathlibNt.SieveTheory.LiuWeight
