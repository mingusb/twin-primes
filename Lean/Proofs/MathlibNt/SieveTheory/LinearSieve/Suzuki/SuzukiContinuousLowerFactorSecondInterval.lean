module
/-
Copyright (c) 2026.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nous Research
-/
public import MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiLemma147ContinuousLowerFactor

@[expose] public section


/-!
# Suzuki's continuous lower factor on the second interval

The factors here are the genuine Proposition 11.8 source series.  The source
integral identities and the already proved first lower interval determine the
upper factor on `[3,5]` and then the lower factor on `[4,6]`.  Suzuki's source
amplitude remains symbolic throughout.
-/

namespace MathlibNt.SieveTheory

open MeasureTheory intervalIntegral Set
open scoped Interval BigOperators
open SuzukiFiniteContinuousLayers
open SwitchingPrinciple.SuzukiLemma144KappaOne

noncomputable section

set_option autoImplicit false

/-- The genuine even source tail `T⁻`. -/
noncomputable def suzukiContinuousLowerTail (s : ℝ) : ℝ :=
  suzukiProposition118SourceTMinus s

/-- The continuous lower factor `F⁻ = 1 - T⁻`. -/
noncomputable def suzukiContinuousLowerFactor (s : ℝ) : ℝ :=
  1 - suzukiContinuousLowerTail s

/-- The continuous upper factor `F⁺ = 1 + T⁺`. -/
noncomputable def suzukiContinuousUpperFactor (s : ℝ) : ℝ :=
  1 + suzukiProposition118SourceTPlus s


/-- Translation of the first upper integral into the usual source/JR
coordinates. -/
private theorem upper_inner_shift {u : ℝ} :
    (∫ x in (3 : ℝ)..u, Real.log (x - 2) / (x - 1)) =
      ∫ t in (2 : ℝ)..(u - 1), Real.log (t - 1) / t := by
  let f : ℝ → ℝ := fun t => Real.log (t - 1) / t
  have h := intervalIntegral.integral_comp_sub_right (a := (3 : ℝ)) (b := u) f 1
  calc
    (∫ x in (3 : ℝ)..u, Real.log (x - 2) / (x - 1)) =
        ∫ x in (3 : ℝ)..u, f (x - 1) := by
      apply intervalIntegral.integral_congr
      intro x _hx
      dsimp [f]
      congr 2; ring
    _ = ∫ t in (2 : ℝ)..(u - 1), f t := by
      convert h using 1; norm_num
    _ = ∫ t in (2 : ℝ)..(u - 1), Real.log (t - 1) / t := by rfl

/-- The production source identity and the first lower interval give the
explicit upper factor on `3 ≤ u ≤ 5`. -/
theorem suzukiContinuousUpperFactor_eq_second_source_formula
    {H : SwitchingPrinciple.SuzukiLemma144KappaOne.Section13HatLayers}
    (hH : SwitchingPrinciple.SuzukiLemma144KappaOne.Section13HatSourceContract H)
    {u : ℝ} (hu₃ : 3 ≤ u) (hu₅ : u ≤ 5) :
    suzukiContinuousUpperFactor u =
      suzukiLowerSieveAmplitude / u *
        (1 + ∫ t in (2 : ℝ)..(u - 1), Real.log (t - 1) / t) := by
  have hsource := suzukiProposition118SourceTPlus_weighted_sub hH
    (x := (3 : ℝ)) (y := u) (by norm_num) hu₃
  have hpoint : ∀ x ∈ Set.uIcc (3 : ℝ) u,
      suzukiProposition118SourceTMinus (x - 1) =
        1 - suzukiLowerSieveAmplitude * (Real.log (x - 2) / (x - 1)) := by
    rw [Set.uIcc_of_le hu₃]
    intro x hx
    have hx₂ : 2 ≤ x - 1 := by linarith [hx.1]
    have hx₄ : x - 1 ≤ 4 := by linarith [hx.2, hu₅]
    have hid := one_sub_suzukiProposition118SourceTMinus_eq_lowerSieveFactorFirstInterval
      hH hx₂ hx₄
    rw [suzukiLowerSieveFactorFirstInterval_eq_log hx₂ hx₄] at hid
    calc
      suzukiProposition118SourceTMinus (x - 1) =
          1 - (1 - suzukiProposition118SourceTMinus (x - 1)) := by ring
      _ = 1 - suzukiLowerSieveAmplitude * Real.log (x - 1 - 1) / (x - 1) := by
        rw [hid]
      _ = 1 - suzukiLowerSieveAmplitude * (Real.log (x - 2) / (x - 1)) := by ring_nf
  rw [intervalIntegral.integral_congr hpoint] at hsource
  have hratio : IntervalIntegrable
      (fun x : ℝ => Real.log (x - 2) / (x - 1)) volume 3 u := by
    apply ContinuousOn.intervalIntegrable
    apply (Real.continuousOn_log.comp
      (continuousOn_id.sub continuousOn_const) ?_).div
      (continuousOn_id.sub continuousOn_const)
    · intro x hx
      rw [Set.uIcc_of_le hu₃] at hx
      change x - 1 ≠ 0
      exact ne_of_gt (by linarith [hx.1] : 0 < x - 1)
    · intro x hx
      rw [Set.uIcc_of_le hu₃] at hx
      change x - 2 ≠ 0
      exact ne_of_gt (by linarith [hx.1] : 0 < x - 2)
  have hone : IntervalIntegrable (fun _x : ℝ => (1 : ℝ)) volume 3 u :=
    continuousOn_const.intervalIntegrable
  rw [intervalIntegral.integral_sub hone
    (hratio.const_mul suzukiLowerSieveAmplitude),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul] at hsource
  rw [upper_inner_shift] at hsource
  have hbase : 3 * suzukiProposition118SourceTPlus 3 =
      suzukiLowerSieveAmplitude - 3 := by
    exact mul_suzukiProposition118SourceTPlus_eq_amplitude_sub hH
      (s := (3 : ℝ)) (by norm_num) (by norm_num)
  have hu0 : u ≠ 0 := by linarith
  unfold suzukiContinuousUpperFactor
  field_simp
  change (1 + suzukiProposition118SourceTPlus u) * u = _
  simp only [smul_eq_mul, mul_one] at hsource
  ring_nf at hsource hbase ⊢
  nlinarith [hsource, hbase]


end


end MathlibNt.SieveTheory
