import RealCutoff

/-! Compare numerical upper envelopes. This statement concerns
upper estimates, not the unknown true order of the count. -/
namespace SingleBase.Pom
open Finset Real
noncomputable section

open Filter SieveFusion ShiftTransfer

theorem discount {x a b : ℝ} (h : Large x) (sm : a ≤ b) :
    limitLine x b ≤ limitLine x a := by
  obtain ⟨p,l,u⟩ := triple h
  apply mul_le_mul_of_nonneg_left _ (show 0 ≤ x by linarith)
  apply exp_le_exp.mpr
  have t := div_pos (by linarith : 0 < log x) (by linarith : 0 < log (log x))
  linarith only [mul_le_mul_of_nonneg_left sm t.le]

theorem eventually_beats (c R : ℝ) (hr : 0 < R) :
    ∀ᶠ x : ℝ in atTop,
      R*((pseudoprimes x).card:ℝ) < limitLine x (third x+c) := by
  have t : Tendsto (fun x => log (third x)) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_log_atTop.comp
      (tendsto_log_atTop.comp tendsto_log_atTop))
  filter_upwards [eventually_large,t.eventually (eventually_ge_atTop (2*R+c+25/2))]
    with x h big
  obtain ⟨p,l,u⟩ := triple h
  have xp : 0 < x := by linarith
  have s : third x+c+2*R ≤ saving (third x) := by
    apply le_trans _ (le_max_right _ _)
    linarith only [show 2*R+c+25/2 ≤ log (third x) from big]
  have v : 1 ≤ log x/log (log x) :=
    (one_le_div (by linarith : 0 < log (log x))).mpr
      (by linarith only [log_le_sub_one_of_pos (by linarith : 0 < log x)])
  have d := (corrected h).trans_le (discount h s)
  have e : 0 ≤ ((pseudoprimes x).card:ℝ) := Nat.cast_nonneg _
  calc
    _ ≤ exp R * (25*((pseudoprimes x).card:ℝ)) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by linarith [add_one_le_exp R]) e
    _ < exp R * limitLine x (third x+c+2*R) := mul_lt_mul_of_pos_left d (exp_pos _)
    _ ≤ _ := by
      unfold limitLine
      rw [mul_left_comm,← exp_add]
      apply mul_le_mul_of_nonneg_left _ xp.le
      exact exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_right v hr.le])

/-- One can absorb any fixed multiplicative constant, even when
the exponent has already been improved by a fixed constant c. -/
theorem ratio (c : ℝ) :
    Tendsto (fun x : ℝ => ((pseudoprimes x).card:ℝ) / limitLine x (third x+c))
      atTop (nhds 0) := by
  refine Metric.tendsto_nhds.mpr fun ε pos => ?_
  filter_upwards [eventually_large,eventually_beats c (1/ε) (by positivity)] with x h b
  have xp : 0 < x := lt_of_lt_of_le (by norm_num) h.1
  have den : 0 < limitLine x (third x+c) := mul_pos xp (exp_pos _)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)]
  rw [div_mul_eq_mul_div,one_mul,div_lt_iff₀ pos,mul_comm] at b
  exact (div_lt_iff₀ den).mpr b

#print axioms eventually_beats
#print axioms ratio

end
end SingleBase.Pom
