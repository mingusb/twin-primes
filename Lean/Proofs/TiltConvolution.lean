module
public import TiltDensity

@[expose] public section


namespace PrimeWindows.Gap.Renewal.Buchstab
open Real Set MeasureTheory Filter
noncomputable section
set_option maxHeartbeats 1150000

/-- Density of the complementary part of the coordinate. -/
def tails (ρ v : ℝ → ℝ) (y t : ℝ) :=
  if t < y then 0 else ∫ a in y..t, v a * kernel ((t-a)/y) * ρ (t-a)

variable {ρ v : ℝ → ℝ} {y : ℝ}

theorem compare {a b : ℝ} {f g : ℝ → ℝ} (ab : a ≤ b)
    (i : IntervalIntegrable g volume a b) (nn : ∀ x ∈ Icc a b, 0 ≤ g x)
    (p : ∀ x ∈ Icc a b, f x ≤ g x) :
    (∫ x in a..b, f x) ≤ ∫ x in a..b, g x := by
  by_cases x : IntervalIntegrable f volume a b
  · exact intervalIntegral.integral_mono_on ab x i p
  rw [intervalIntegral.integral_undef x]
  exact intervalIntegral.integral_nonneg ab nn

theorem as_integral {t : ℝ} (a : 0 < y) (b : y ≤ t) :
    smooth (t/y) = ∫ r in y..t, density (r/y)/y * kernel ((t-r)/y) := by
  rw [smooth,max_eq_right ((one_le_div a).mpr b),← units integrand a,
    ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le b]
  intro s _
  unfold integrand kernel
  dsimp only
  rw [show -15*((t-s)/y) = -15*(t/y) + 15*(s/y) by ring, exp_add]
  ring

theorem rate_bound (h : Prefix y v) (cap : ∀ u ≥ 0, ρ u ≤ 1) (t : ℝ) :
    tails ρ v y t ≤ smooth (t/y) := by
  unfold tails
  split
  · exact positive _
  · rename_i le
    have l := le_of_not_gt le
    rw [as_integral h.pos l]
    have c : Continuous (fun r => density (r/y)/y * kernel ((t-r)/y)) :=
      ((continuous_density.comp (continuous_id.div_const _)).div_const _).mul
        (by unfold kernel; fun_prop)
    apply compare l (c.intervalIntegrable _ _)
    · exact fun _ _ => mul_nonneg (div_nonneg (nonneg _ _) h.pos.le) (exp_pos _).le
    intro r hr
    have pos := (show 0 ≤ kernel ((t-r)/y) from (exp_pos _).le)
    exact (mul_le_of_le_one_right (mul_nonneg (h.nn _ hr.1) pos)
      (cap _ (sub_nonneg.mpr hr.2))).trans (mul_le_mul_of_nonneg_right (dominates h hr.1) pos)

/-- Distinguish the atom at an empty list from all nonempty lists.
Lengths in this expression use the same 10⁻⁹ units as the certificate. -/
def tilted (p : Cubic) (ρ v : ℝ → ℝ) (y : ℝ) :=
  ∫ t in (0:ℝ)..Y, curve p t * (kernel (t/y)*ρ t + tails ρ v y t)

theorem together (p : Cubic) (h : Prefix y v) (cap : ∀ u ≥ 0, ρ u ≤ 1) :
    tilted p ρ v y ≤ (∫ t in (0:ℝ)..Y, actual p y t) +
      ∫ t in (0:ℝ)..Y, projected p y t := by
  have ha : IntervalIntegrable (actual p y) volume 0 Y :=
    (on_range p le_rfl (Nat.cast_nonneg _)).mul_continuousOn
      (show Continuous (fun t => exp ((-15/y)*t)) by fun_prop).continuousOn
  have hb := (parts p h.pos).integrable 0 Y le_rfl (Nat.cast_nonneg _) le_rfl
  have nn : ∀ x : ℝ, 0 ≤ curve p x := fun _ => mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
  rw [← intervalIntegral.integral_add ha hb]
  apply compare (Nat.cast_nonneg _) (ha.add hb)
  · intro t _
    exact add_nonneg (mul_nonneg (nn _) (exp_pos _).le) (mul_nonneg (nn _) (positive _))
  intro t z
  unfold actual projected
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (nn _)
  apply add_le_add _ (rate_bound h cap t)
  rw [kernel,show -15/y*t = -15*(t/y) by ring]
  exact mul_le_of_le_one_right (exp_pos _).le (cap _ z.1)

#print axioms together

end
end PrimeWindows.Gap.Renewal.Buchstab
