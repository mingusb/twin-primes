module
public import GapAtomBudget
public import GapContinuousCharge

@[expose] public section


/-! Multiply by T for the horizontal scale and K for vertical rounding.
The input M is the unscaled one-coordinate integral. -/
namespace PrimeWindows.Gap.Renewal
open Real MeasureTheory Set
noncomputable section

def actual (p : Cubic) (y t : ℝ) := curve p t * exp ((-15/y)*t)

theorem empty_cost {p : Cubic} (v : Valid p) {y : ℝ} (pos : 0 < y)
    {a : ℕ} (top : y ≤ a) (size : a ≤ 7000000) :
    15*(∫ t in (0:ℝ)..Y, actual p y t) ≤ (atom p a:ℝ) := by
  have hi : (0:ℝ) ≤ Y := Nat.cast_nonneg _
  have ct : Continuous (fun t : ℝ => exp ((-15/y)*t)) := by fun_prop
  have b : IntervalIntegrable (actual p y) volume 0 Y :=
    (on_range p le_rfl hi).mul_continuousOn ct.continuousOn
  have ha : (0:ℝ) < a := pos.trans_le top
  have e : -15/y ≤ -15/(a:ℝ) := by
    rw [div_le_div_iff₀ pos ha]
    linarith only [top]
  apply le_trans _ (atom_budget v (by exact_mod_cast ha) size)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply intervalIntegral.integral_mono_on hi b (decay_finite p le_rfl hi)
  intro x hx
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right e hx.1))
    (show 0 ≤ curve p x from mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _))

theorem price {p : Cubic} (s : Valid p) {v g : ℝ → ℝ} (h : Law v)
    {H : ℝ → ℝ → ℝ} {i : ℕ} (hi : i < 107)
    (d : Density p v H g (T*cut (i+1))) {M : ℝ}
    (bound : M*T*K ≤ (∫ t in (0:ℝ)..Y, actual p (T*cut (i+1)) t) +
      ∫ t in ((band i).2:ℝ)..Y, g t) :
    M*K ≤ (allowance p (band i):ℝ) := by
  obtain ⟨_,z,lo,up⟩ := cover_band hi
  have tp : (0:ℝ) < T := by norm_num [T]
  have pos := mul_pos tp (cut_pos (i+1))
  have a := empty_cost s pos up z
  have b := continuous_budget s h pos d lo up (by unfold Y; omega) (in_grid i)
  have c := up_cast (atom p (band i).1 + continuousSum p (band i).1 (band i).2)
    (15*T) (by decide)
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at c
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < 15*T by positivity)
  unfold allowance
  linarith only [a,b,bound,c]

#print axioms empty_cost
#print axioms price

end
end PrimeWindows.Gap.Renewal
