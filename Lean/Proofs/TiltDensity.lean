module
public import IntegralScores

@[expose] public section


namespace PrimeWindows.Gap.Renewal.Buchstab
open Real Set MeasureTheory Filter
noncomputable section
set_option maxHeartbeats 1150000

/-- Upper version of the list recursion in Song and Yue 3.979.
The variable has not been divided by the cutoff. -/
structure Prefix (y : ℝ) (v : ℝ → ℝ) : Prop where
  pos : 0 < y
  nn : ∀ t ≥ y, 0 ≤ v t
  finite : ∀ u ≥ y, IntervalIntegrable v volume y u
  first : ∀ t ∈ Icc y (2*y), t * v t ≤ 1
  next : ∀ t ≥ 2*y, t * v t ≤ 1 + ∫ s in y..t-y, v s

variable {y : ℝ} {v : ℝ → ℝ}

theorem units (f : ℝ → ℝ) {b : ℝ} (p : 0 < y) :
    (∫ s in y..b, f (s/y)/y) = ∫ s in (1:ℝ)..b/y, f s := by
  have t : (∫ s in y..b, f (s/y)/y) = (∫ s in y..b, f (s/y)) * y⁻¹ := by
    rw [← intervalIntegral.integral_mul_const]
    simp only [div_eq_mul_inv]
  rw [t, intervalIntegral.integral_comp_div f p.ne',smul_eq_mul,
    div_self p.ne',mul_comm y,mul_assoc,mul_inv_cancel₀ p.ne',mul_one]

theorem prefix_bounds (h : Prefix y v) (m : ℕ) {x : ℝ} (p : y ≤ x)
    (b : x/y ≤ (m:ℝ)+2) : v x ≤ density (x/y)/y := by
  have hy := h.pos
  have hx := hy.trans_le p
  have lo := (one_le_div hy).mpr p
  induction m generalizing x with
  | zero =>
    have a : x/y ≤ 2 := by simpa using b
    rw [density_law.initial _ ⟨lo,a⟩,show 1/(x/y)/y = 1/x by field_simp,le_div_iff₀ hx,mul_comm]
    exact h.first _ ⟨p,(div_le_iff₀ hy).mp a⟩
  | succ m ih =>
    by_cases w : x/y ≤ 2
    · rw [density_law.initial _ ⟨lo,w⟩]
      rw [show 1/(x/y)/y = 1/x by field_simp,le_div_iff₀ hx,mul_comm]
      exact h.first _ ⟨p,(div_le_iff₀ hy).mp w⟩
    have step : 2*y ≤ x := (le_div_iff₀ hy).mp (le_of_not_ge w)
    have r : y ≤ x-y := by linarith
    have upper : Continuous (fun s => density (s/y)/y) :=
      (continuous_density.comp (continuous_id.div_const y)).div_const y
    have en : (∫ s in y..x-y, v s) ≤ (∫ s in y..x-y, density (s/y)/y) := by
      apply intervalIntegral.integral_mono_on r (h.finite _ r) (upper.intervalIntegrable _ _)
      intro s m
      apply ih m.1
      · have u := div_le_div_of_nonneg_right m.2 hy.le
        rw [sub_div,div_self hy.ne'] at u
        push_cast at b
        linarith
      all_goals first | exact hy.trans_le m.1 | exact (one_le_div hy).mpr m.1
    rw [units density hy,sub_div,div_self hy.ne'] at en
    have u := density_law.step _ (le_of_not_ge w)
    have l := (h.next x step).trans (add_le_add (le_refl 1) en)
    rw [← u] at l
    apply le_of_mul_le_mul_left _ hx
    convert l using 1
    ring
theorem dominates (h : Prefix y v) {x : ℝ} (p : y ≤ x) :
    v x ≤ density (x/y)/y :=
  prefix_bounds h ⌈x/y⌉₊ p (by linarith [Nat.le_ceil (x/y)])
#print axioms dominates

end
end PrimeWindows.Gap.Renewal.Buchstab
