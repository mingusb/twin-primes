module
public import ShiftSlack
public import Mathlib.Analysis.Complex.Norm

@[expose] public section


/-! One independent coefficient for each prescribed factor permits
absolute values *after* the residual average, uniformly for any subfamily.
No absolute value is asserted inside the well-factorable average. -/
namespace PrimeWindows.FixedShift
open Finset Filter Real
noncomputable section

def signWeight (z : ℂ) := (‖z‖ : ℂ) / z

theorem sign_norm (z : ℂ) : ‖signWeight z‖ ≤ 1 := by
  by_cases h : z = 0
  · simp [signWeight,h]
  have a := norm_ne_zero_iff.mpr h
  simp [signWeight,div_self a]

theorem sign_apply (z : ℂ) : signWeight z * z = (‖z‖ : ℂ) := by
  by_cases h : z = 0
  · simp [h]
  exact div_mul_cancel₀ _ h

variable {I : Type} {D : Finset I} {f : I → ℂ} {B : ℝ}

theorem dual (bound : ∀ b : I → ℂ, (∀ i, ‖b i‖ ≤ 1) →
    ‖∑ i ∈ D, b i * f i‖ ≤ B) :
    ∑ i ∈ D, ‖f i‖ ≤ B := by
  have h := bound (fun i => signWeight (f i)) (fun i => sign_norm (f i))
  simp only [sign_apply,← Complex.ofReal_sum,Complex.norm_real,Real.norm_eq_abs] at h
  exact (le_abs_self _).trans h

theorem all_subfamilies (bound : ∑ i ∈ D, ‖f i‖ ≤ B) {S : Finset I} (sub : S ⊆ D)
    (b : I → ℂ) (h : ∀ i ∈ S, ‖b i‖ ≤ 1) :
    ‖∑ i ∈ S, b i * f i‖ ≤ B := by
  refine (norm_sum_le _ _).trans (le_trans ?_ bound)
  have l : (∑ i ∈ S, ‖f i‖) ≤ ∑ i ∈ D, ‖f i‖ :=
    sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => norm_nonneg _
  refine le_trans (sum_le_sum fun i hi => ?_) l
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (h i hi)

theorem zhu_sum (bound : ∑ i ∈ D, ‖f i‖ ≤ B) {S : Finset I} (sub : S ⊆ D) :
    ‖∑ i ∈ S, f i‖ ≤ B := by
  simpa using all_subfamilies bound sub (fun _ => 1) (by simp)

#print axioms dual
#print axioms zhu_sum


end
end PrimeWindows.FixedShift
