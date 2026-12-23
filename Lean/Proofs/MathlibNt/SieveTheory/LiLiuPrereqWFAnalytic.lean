module
public import MathlibNt.SieveTheory.LiLiuPrereqWFParameters
public import MathlibNt.SieveTheory.JurkatRichert1965Section13HatSource
public import MathlibNt.SieveTheory.SuzukiLemma132SlackFinal
public import MathlibNt.SieveTheory.SuzukiLemma144LiteralAllDepthUniformInS

@[expose] public section


/-!
# Exponential control from the constructed JR hat producer

The factor `s` is cancelled against the denominator of the actual hat formula.
The all-depth theorem is used only in its moving range and at its rounded
natural cutoff. Constants are selected before the sieve, density, and depth.
-/

namespace MathlibNt.SieveTheory.LiLiuPrereqWF.SmallRosser

open LinearSieve SwitchingPrinciple SuzukiFiniteContinuousLayers
open SwitchingPrinciple.SuzukiLemma144KappaOne
open scoped Classical

namespace JR
export JurkatRichert1965ChenGammaOneQOne
  (jr1965DelayConstant jr1965F jr1965f jr1965HatPlus jr1965HatMinus
    jr1965Section13HatLayers jr1965Section13HatSourceContract
    jr1965HatPlus_eq jr1965HatMinus_eq
    abs_jr1965F_sub_one_le_exp abs_jr1965f_sub_one_le_exp)
end JR

noncomputable def jrHatDecayConstant : ℝ := Real.exp 2 * (1 + Real.exp 1)

theorem jrHatDecayConstant_pos : 0 < jrHatDecayConstant := by
  unfold jrHatDecayConstant
  positivity

private theorem shift_difference_bound (g h : ℝ → ℝ)
    (hg : ∀ t : ℝ, 1 ≤ t →
      |g t - 1| ≤ JR.jr1965DelayConstant * Real.exp 2 * Real.exp (-t))
    (hh : ∀ t : ℝ, 1 ≤ t →
      |h t - 1| ≤ JR.jr1965DelayConstant * Real.exp 2 * Real.exp (-t))
    {s : ℝ} (hs : 2 ≤ s) :
    g s - h (s - 1) ≤
      JR.jr1965DelayConstant * (jrHatDecayConstant * Real.exp (-s)) := by
  have hg' := (abs_le.mp (hg s (by linarith))).2
  have hh' := (abs_le.mp (hh (s - 1) (by linarith))).1
  have he : JR.jr1965DelayConstant * Real.exp 2 * Real.exp (-s) +
      JR.jr1965DelayConstant * Real.exp 2 * Real.exp (-(s - 1)) =
        JR.jr1965DelayConstant * (jrHatDecayConstant * Real.exp (-s)) := by
    rw [show -(s - 1) = -s + 1 by ring, Real.exp_add]
    unfold jrHatDecayConstant
    ring
  linarith

theorem jr_hat_mul_coordinate_le_exp (sign : ErrorSign) {s : ℝ} (hs : 2 ≤ s) :
    s * JR.jr1965Section13HatLayers.T sign s ≤
      jrHatDecayConstant * Real.exp (-s) := by
  have hc : 0 < JR.jr1965DelayConstant := by
    unfold JR.jr1965DelayConstant
    positivity
  have hs0 : 0 < s := by linarith
  have hplus := shift_difference_bound JR.jr1965F JR.jr1965f
    (fun _ ht => JR.abs_jr1965F_sub_one_le_exp ht)
    (fun _ ht => JR.abs_jr1965f_sub_one_le_exp ht) hs
  cases sign with
  | plus =>
      change s * JR.jr1965HatPlus s ≤ _
      rw [JR.jr1965HatPlus_eq (by linarith)]
      have heq : s * ((JR.jr1965F s - JR.jr1965f (s - 1)) /
          (JR.jr1965DelayConstant * s)) =
          (JR.jr1965F s - JR.jr1965f (s - 1)) / JR.jr1965DelayConstant := by
        field_simp
      rw [heq]
      exact (div_le_iff₀ hc).mpr (hplus.trans_eq (mul_comm _ _))
  | minus =>
      change s * JR.jr1965HatMinus s ≤ _
      rw [JR.jr1965HatMinus_eq hs]
      have hF := (abs_le.mp (JR.abs_jr1965F_sub_one_le_exp
        (show 1 ≤ s - 1 by linarith))).2
      have hf := (abs_le.mp (JR.abs_jr1965f_sub_one_le_exp
        (show 1 ≤ s by linarith))).1
      have hn : JR.jr1965F (s - 1) - JR.jr1965f s ≤
          JR.jr1965DelayConstant * (jrHatDecayConstant * Real.exp (-s)) := by
        have he : JR.jr1965DelayConstant * Real.exp 2 * Real.exp (-(s - 1)) +
            JR.jr1965DelayConstant * Real.exp 2 * Real.exp (-s) =
              JR.jr1965DelayConstant * (jrHatDecayConstant * Real.exp (-s)) := by
          rw [show -(s - 1) = -s + 1 by ring, Real.exp_add]
          unfold jrHatDecayConstant
          ring
        linarith
      have heq : s * ((JR.jr1965F (s - 1) - JR.jr1965f s) /
          (JR.jr1965DelayConstant * s)) =
          (JR.jr1965F (s - 1) - JR.jr1965f s) / JR.jr1965DelayConstant := by
        field_simp
      rw [heq]
      exact (div_le_iff₀ hc).mpr (hn.trans_eq (mul_comm _ _))

theorem jr_errorEnvelope_le_exp (N : ℕ) {R s : ℝ}
    (hs : 2 ≤ s) (hbudget : s ^ 13 ≤ Real.log R) :
    errorEnvelope JR.jr1965Section13HatLayers N R 12 s ≤
      Real.exp 1 * (jrHatDecayConstant * Real.exp (-s)) := by
  have ht : 0 ≤ s * JR.jr1965Section13HatLayers.T (ErrorSign.ofDepth N) s :=
    mul_nonneg (by linarith)
      (JR.jr1965Section13HatSourceContract.positive _ _ (by linarith)).le
  have he := moving_envelope_le_exp_one (by linarith : 0 < s) hbudget
  have hh := jr_hat_mul_coordinate_le_exp (ErrorSign.ofDepth N) hs
  unfold errorEnvelope Section13HatLayers.kappaHat
  norm_num only [sub_self, zero_add, Real.rpow_one]
  rw [show s ^ (12 : ℝ) = s ^ (12 : ℕ) from Real.rpow_natCast s 12, mul_assoc]
  exact (mul_le_mul_of_nonneg_right he ht).trans
    (mul_le_mul_of_nonneg_left hh (Real.exp_pos 1).le)


theorem sourceParameters_twelve_third_five :
    SuzukiClaim145SourceParameters 12 (1 / 3) 5 := by
  constructor <;> norm_num


end MathlibNt.SieveTheory.LiLiuPrereqWF.SmallRosser
