import TailEstimate

/-! Among prime starts in (X,2X], the fraction for which the
neighbor two units later has at most k prime factors tends to zero.
The factor count includes multiplicity. The threshold k is fixed. -/
namespace GapTwo.Tail
open Strip Strip.Survivor Strip.Survivor.Ordinary Finset Filter Real
open scoped Topology
noncomputable section

theorem negligible {δ : ℝ} (d : 0 < δ) : ∀ᶠ X : ℕ in atTop,
    forecast X < δ * (primes X).card := by
  filter_upwards [band_limit.eventually (lt_mem_nhds (show (1:ℝ)/2 < 1 by norm_num)),
    logX.eventually (eventually_gt_atTop (4*c₂/δ)), eventually_gt_atTop 1] with X p l x
  have xp : 0 < (X:ℝ) := by exact_mod_cast (show 0 < X by omega)
  have lx := Real.log_pos (by exact_mod_cast x : 1 < (X:ℝ))
  rw [lt_div_iff₀ xp] at p
  rw [div_lt_iff₀ d] at l
  rw [forecast,div_lt_iff₀ (by positivity)]
  linarith only [mul_lt_mul_of_pos_right p (mul_pos d lx),mul_lt_mul_of_pos_right l xp]

theorem rare (k : ℕ) {ε : ℝ} (e : 0 < ε) : ∀ᶠ X : ℕ in atTop,
    ((few X k).card:ℝ) < ε * (primes X).card := by
  let δ := ε * (1/2:ℝ)^k / 2
  have d : 0 < δ := by unfold δ; positivity
  obtain ⟨P,h,b⟩ := choose d
  filter_upwards [bound h k,negligible d] with X t u
  have m := mul_le_mul_of_nonneg_right b.le (Nat.cast_nonneg (α:=ℝ) (primes X).card)
  apply (mul_lt_mul_iff_left₀ (show 0 < (1/2:ℝ)^k by positivity)).mp
  unfold δ at *
  linarith only [t,u,m]

theorem rare_limit (k : ℕ) : Tendsto
    (fun X : ℕ => ((few X k).card:ℝ) / (primes X).card) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε e
  filter_upwards [rare k e] with X h
  have p : 0 < ((primes X).card:ℝ) :=
    pos_of_mul_pos_right (lt_of_le_of_lt (Nat.cast_nonneg _) h) e.le
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity),div_lt_iff₀ p]
  exact h

#print axioms rare_limit
end
end GapTwo.Tail
