import TiltAtom

namespace PrimeWindows.Gap.Renewal.Buchstab
open Real Set MeasureTheory Filter
noncomputable section
set_option maxHeartbeats 1150000

/-- One missing site. Here the lengths are in log-x units. -/
def missing (ρ v : ℝ → ℝ) (y : ℝ) :=
  ∫ t in (0:ℝ)..0.2866, exp (12.95*t)*(kernel (t/y)*ρ t + tails ρ v y t)

theorem charge {y : ℝ} {ρ v : ℝ → ℝ} (law : Prefix y v) (u : y ≤ 0.007)
    (cap : ∀ x ≥ 0, ρ x ≤ 1) : missing ρ v y ≤ 0.121 := by
  let a (t : ℝ) := exp (12.95*t) * kernel (t/y)
  have hy := law.pos
  have ca : Continuous a := by unfold a kernel; fun_prop
  have cb : Continuous (other y) :=
    (show Continuous (fun t : ℝ => exp (12.95*t)) by fun_prop).mul
      (cont.comp (continuous_id.div_const _))
  have pre : missing ρ v y ≤ (∫ t in (0:ℝ)..0.2866, a t) +
      ∫ t in (0:ℝ)..0.2866, other y t := by
    rw [← intervalIntegral.integral_add (ca.intervalIntegrable _ _) (cb.intervalIntegrable _ _)]
    apply compare (by norm_num) ((ca.add cb).intervalIntegrable _ _)
    · intro t _
      exact add_nonneg (mul_nonneg (exp_pos _).le (exp_pos _).le)
        (mul_nonneg (exp_pos _).le (positive _))
    intro t h
    simp only [Pi.add_apply,a,other,← mul_add]
    exact mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_of_le_one_right (exp_pos _).le (cap _ h.1)) (rate_bound law cap _)) (exp_pos _).le
  have x : 0 ≤ 2*y := by positivity
  have z : 2*y ≤ 0.2866 := by linarith
  have first := weighted_cap x (fun t _ => bound_short hy t)
  have second := weighted_cap z (fun _ v => bound_long hy v.1)
  have nil : Omitted.band 0 = 0 := by simp [Omitted.band]
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (cb.intervalIntegrable 0 (2*y)) (cb.intervalIntegrable (2*y) 0.2866)] at pre
  apply pre.trans
  apply le_trans _ (Omitted.projection_cap u)
  apply add_le_add (atom_price hy u)
  linarith only [first,second,nil]

/-- A failing window forces the two tilts at the same time. -/
theorem window {scale c s y : ℝ} (hi : scale ≤ 27*y/25)
    (cut : scale < 0.007) (hit : max s 0.239258 < c + 1.5*scale)
    (le : c ≤ s) :
    0.228758 < s ∧ s - c ≤ 1.62*y ∧ 0.0599995+78*0.0021581 < s := by
  obtain ⟨a,b⟩ := max_lt_iff.mp hit
  constructor
  · linarith
  constructor
  · linarith
  · linarith
#print axioms charge
#print axioms window

end
end PrimeWindows.Gap.Renewal.Buchstab
