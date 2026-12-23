module
public import MathlibNt.SieveTheory.LinearSieve.DimensionOneUpperFactor
public import MathlibNt.SieveTheory.Switching.WeightedCounting

@[expose] public section


/-!
# Source sieve carriers and Jurkat--Richert factors

The literal source cutoffs define sieve carriers and arithmetic-progression
remainders, including exceptional endpoints. Conditioned carriers and explicit
upper linear-sieve factors retain their precise boundary conventions.

All declarations retain the `MathlibNt.SieveTheory.SwitchingPrinciple` namespace.
-/

open scoped ArithmeticFunction.Moebius
open scoped ArithmeticFunction.zeta

set_option maxHeartbeats 6000000

namespace MathlibNt.SieveTheory.SwitchingPrinciple

open Real Finset
open MeasureTheory intervalIntegral

open scoped Classical
open scoped Asymptotics

namespace Internal
end Internal

open Internal
































namespace Internal


end Internal














private lemma jurkatRichertInnerIntegral_three :
    jurkatRichertInnerIntegral 3 = 0 := by
  norm_num [jurkatRichertInnerIntegral]

private lemma jurkatRichertUpperLinearSieveFactor_integral_branch {a : ℝ}
    (ha : a ∈ Set.Icc (1 / 10 : ℝ) (1 / 5 : ℝ)) :
    jurkatRichertUpperLinearSieveFactor (5 - 10 * a) =
      2 * Real.exp Real.eulerMascheroniConstant / (5 - 10 * a) *
        (1 + jurkatRichertInnerIntegral (5 - 10 * a)) := by
  unfold jurkatRichertUpperLinearSieveFactor
  split_ifs with h
  · have hs : 5 - 10 * a = 3 := by linarith [ha.2]
    rw [hs, jurkatRichertInnerIntegral_three]
    ring
  · rfl

private lemma jurkatRichertUpperLinearSieveFactor_base_branch {a : ℝ}
    (ha : a ∈ Set.Icc (1 / 5 : ℝ) (1 / 3 : ℝ)) :
    jurkatRichertUpperLinearSieveFactor (5 - 10 * a) =
      2 * Real.exp Real.eulerMascheroniConstant / (5 - 10 * a) := by
  unfold jurkatRichertUpperLinearSieveFactor
  rw [if_pos (by linarith [ha.1])]

/-- The zero-epsilon Jurkat--Richert weight is continuous on the medium-prime
exponent interval. -/
theorem jurkatRichertUpperLinearSieveFactor_zeroEpsilon_continuousOn :
    ContinuousOn (fun a : ℝ => jurkatRichertUpperLinearSieveFactor (5 - 10 * a))
      (Set.Icc (1 / 10 : ℝ) (1 / 3 : ℝ)) := by
  have hleft : ContinuousOn
      (fun a : ℝ => jurkatRichertUpperLinearSieveFactor (5 - 10 * a))
      (Set.Icc (1 / 10 : ℝ) (1 / 5 : ℝ)) := by
    have hinner : ContinuousOn (fun a : ℝ =>
        jurkatRichertInnerIntegral (5 - 10 * a))
        (Set.Icc (1 / 10 : ℝ) (1 / 5 : ℝ)) := by
      apply continuousOn_jurkatRichertInnerIntegral.comp
        (continuousOn_const.sub (continuousOn_const.mul continuousOn_id))
      intro a ha
      change 3 ≤ 5 - 10 * a ∧ 5 - 10 * a ≤ 4
      constructor <;> linarith [ha.1, ha.2]
    have hbranch : ContinuousOn (fun a : ℝ =>
        2 * Real.exp Real.eulerMascheroniConstant / (5 - 10 * a) *
          (1 + jurkatRichertInnerIntegral (5 - 10 * a)))
        (Set.Icc (1 / 10 : ℝ) (1 / 5 : ℝ)) := by
      apply (continuousOn_const.div
        (continuousOn_const.sub (continuousOn_const.mul continuousOn_id)) ?_).mul
          (continuousOn_const.add hinner)
      intro a ha
      change 5 - 10 * a ≠ 0
      linarith [ha.2]
    exact hbranch.congr
      (fun a ha => jurkatRichertUpperLinearSieveFactor_integral_branch ha)
  have hright : ContinuousOn
      (fun a : ℝ => jurkatRichertUpperLinearSieveFactor (5 - 10 * a))
      (Set.Icc (1 / 5 : ℝ) (1 / 3 : ℝ)) := by
    have hbranch : ContinuousOn (fun a : ℝ =>
        2 * Real.exp Real.eulerMascheroniConstant / (5 - 10 * a))
        (Set.Icc (1 / 5 : ℝ) (1 / 3 : ℝ)) := by
      apply continuousOn_const.div
        (continuousOn_const.sub (continuousOn_const.mul continuousOn_id))
      intro a ha
      change 5 - 10 * a ≠ 0
      linarith [ha.2]
    exact hbranch.congr
      (fun a ha => jurkatRichertUpperLinearSieveFactor_base_branch ha)
  rw [← Set.Icc_union_Icc_eq_Icc (by norm_num : (1 / 10 : ℝ) ≤ 1 / 5)
    (by norm_num : (1 / 5 : ℝ) ≤ 1 / 3)]
  exact hleft.union_of_isClosed hright isClosed_Icc isClosed_Icc




private lemma jurkatRichertUpperLinearSieveFactor_base_integral :
    (∫ a in (1 / 10 : ℝ)..1 / 3,
        (2 * Real.exp Real.eulerMascheroniConstant / (5 - 10 * a)) / a) =
      (2 * Real.exp Real.eulerMascheroniConstant / 5) * Real.log 8 := by
  let C : ℝ := 2 * Real.exp Real.eulerMascheroniConstant
  let G : ℝ → ℝ := fun a =>
    (C / 5) * (Real.log a - Real.log (1 - 2 * a))
  have hint : IntervalIntegrable
      (fun a : ℝ => (C / (5 - 10 * a)) / a) volume (1 / 10) (1 / 3) := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le (by norm_num : (1 / 10 : ℝ) ≤ 1 / 3)]
    apply ContinuousOn.div
    · apply continuousOn_const.div
        (continuousOn_const.sub (continuousOn_const.mul continuousOn_id))
      intro a ha
      change 5 - 10 * a ≠ 0
      linarith [ha.2]
    · exact continuousOn_id
    · intro a ha
      change a ≠ 0
      linarith [ha.1]
  have hG : ∀ a ∈ Set.uIcc (1 / 10 : ℝ) (1 / 3),
      HasDerivAt G ((C / (5 - 10 * a)) / a) a := by
    intro a ha
    rw [Set.uIcc_of_le (by norm_num : (1 / 10 : ℝ) ≤ 1 / 3)] at ha
    have ha0 : a ≠ 0 := by linarith [ha.1]
    have hlin0 : 1 - 2 * a ≠ 0 := by linarith [ha.2]
    have hlin : HasDerivAt (fun x : ℝ => 1 - 2 * x) (-2) a := by
      simpa only [id_eq, mul_one] using
        ((hasDerivAt_id a).const_mul (2 : ℝ)).const_sub (1 : ℝ)
    have h := ((Real.hasDerivAt_log ha0).sub
      ((Real.hasDerivAt_log hlin0).comp a hlin)).const_mul (C / 5)
    have hderiv :
        C / (5 - 10 * a) / a =
          C / 5 * (a⁻¹ - (1 - 2 * a)⁻¹ * (-2)) := by
      rw [show 5 - 10 * a = 5 * (1 - 2 * a) by ring]
      field_simp [ha0, hlin0]
      ring
    dsimp [G]
    rw [hderiv]
    exact h
  have heval :
      G (1 / 3) - G (1 / 10) = (C / 5) * Real.log 8 := by
    dsimp [G]
    rw [show (1 : ℝ) - 2 * (1 / 3) = 1 / 3 by norm_num]
    rw [sub_self, mul_zero, zero_sub]
    rw [← Real.log_div (by norm_num : (1 / 10 : ℝ) ≠ 0)
      (by norm_num : (1 : ℝ) - 2 * (1 / 10) ≠ 0)]
    norm_num
    rw [show (1 / 8 : ℝ) = (8 : ℝ)⁻¹ by norm_num, Real.log_inv]
    ring
  change (∫ a in (1 / 10 : ℝ)..1 / 3, (C / (5 - 10 * a)) / a) =
    (C / 5) * Real.log 8
  calc
    (∫ a in (1 / 10 : ℝ)..1 / 3, (C / (5 - 10 * a)) / a) =
        G (1 / 3) - G (1 / 10) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt hG hint
    _ = (C / 5) * Real.log 8 := heval

private lemma jurkatRichertUpperLinearSieveFactor_inner_correction_integral :
    (∫ a in (1 / 10 : ℝ)..1 / 5,
        ((2 * Real.exp Real.eulerMascheroniConstant / (5 - 10 * a)) *
          jurkatRichertInnerIntegral (5 - 10 * a)) / a) =
      (Real.exp Real.eulerMascheroniConstant / 5) * jurkatRichertK := by
  let C : ℝ := 2 * Real.exp Real.eulerMascheroniConstant
  let g : ℝ → ℝ := fun u =>
    (10 * C / (u * (5 - u))) * jurkatRichertInnerIntegral u
  have hpoint : Set.EqOn
      (fun a : ℝ => ((C / (5 - 10 * a)) *
        jurkatRichertInnerIntegral (5 - 10 * a)) / a)
      (fun a : ℝ => g (5 - 10 * a))
      (Set.uIcc (1 / 10 : ℝ) (1 / 5 : ℝ)) := by
    intro a ha
    rw [Set.uIcc_of_le (by norm_num : (1 / 10 : ℝ) ≤ 1 / 5)] at ha
    have ha0 : a ≠ 0 := by linarith [ha.1]
    have hs0 : 5 - 10 * a ≠ 0 := by linarith [ha.2]
    have h5s0 : 5 - (5 - 10 * a) ≠ 0 := by linarith [ha.1]
    dsimp [g]
    field_simp [ha0, hs0, h5s0]
    ring
  have hchange :
      (∫ a in (1 / 10 : ℝ)..1 / 5, g (5 - 10 * a)) =
        (1 / 10 : ℝ) * ∫ u in (3 : ℝ)..4, g u := by
    have h := intervalIntegral.integral_comp_sub_mul
      (f := g) (a := (1 / 10 : ℝ)) (b := (1 / 5 : ℝ))
      (c := (10 : ℝ)) (by norm_num) (5 : ℝ)
    norm_num at h ⊢
  have hg :
      (∫ u in (3 : ℝ)..4, g u) = C * jurkatRichertK := by
    unfold jurkatRichertK
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro u hu
    dsimp [g]
    ring
  change (∫ a in (1 / 10 : ℝ)..1 / 5,
      ((C / (5 - 10 * a)) * jurkatRichertInnerIntegral (5 - 10 * a)) / a) =
    (Real.exp Real.eulerMascheroniConstant / 5) * jurkatRichertK
  calc
    (∫ a in (1 / 10 : ℝ)..1 / 5,
        ((C / (5 - 10 * a)) * jurkatRichertInnerIntegral (5 - 10 * a)) / a) =
        ∫ a in (1 / 10 : ℝ)..1 / 5, g (5 - 10 * a) :=
      intervalIntegral.integral_congr hpoint
    _ = (1 / 10 : ℝ) * ∫ u in (3 : ℝ)..4, g u := hchange
    _ = (1 / 10 : ℝ) * (C * jurkatRichertK) := by rw [hg]
    _ = (Real.exp Real.eulerMascheroniConstant / 5) * jurkatRichertK := by
      dsimp [C]
      ring

/-- Exact zero-epsilon weighted integral used in the varying-`q` prime sum. -/
theorem jurkatRichertUpperLinearSieveFactor_zeroEpsilon_integral :
    (∫ a in (1 / 10 : ℝ)..1 / 3,
        jurkatRichertUpperLinearSieveFactor (5 - 10 * a) / a) =
      (2 * Real.exp Real.eulerMascheroniConstant / 5) *
        (Real.log 8 + jurkatRichertK / 2) := by
  let C : ℝ := 2 * Real.exp Real.eulerMascheroniConstant
  let w : ℝ → ℝ := fun a =>
    jurkatRichertUpperLinearSieveFactor (5 - 10 * a) / a
  let b : ℝ → ℝ := fun a => (C / (5 - 10 * a)) / a
  let c : ℝ → ℝ := fun a =>
    ((C / (5 - 10 * a)) * jurkatRichertInnerIntegral (5 - 10 * a)) / a
  have hwcont : ContinuousOn w (Set.Icc (1 / 10 : ℝ) (1 / 3 : ℝ)) := by
    dsimp [w]
    apply jurkatRichertUpperLinearSieveFactor_zeroEpsilon_continuousOn.div
      continuousOn_id
    intro a ha
    change a ≠ 0
    linarith [ha.1]
  have hbcont : ContinuousOn b (Set.Icc (1 / 10 : ℝ) (1 / 3 : ℝ)) := by
    dsimp [b]
    apply (continuousOn_const.div
      (continuousOn_const.sub (continuousOn_const.mul continuousOn_id)) ?_).div
        continuousOn_id
    · intro a ha
      change a ≠ 0
      linarith [ha.1]
    · intro a ha
      change 5 - 10 * a ≠ 0
      linarith [ha.2]
  have hccont : ContinuousOn c (Set.Icc (1 / 10 : ℝ) (1 / 5 : ℝ)) := by
    have hinner : ContinuousOn (fun a : ℝ =>
        jurkatRichertInnerIntegral (5 - 10 * a))
        (Set.Icc (1 / 10 : ℝ) (1 / 5 : ℝ)) := by
      apply continuousOn_jurkatRichertInnerIntegral.comp
        (continuousOn_const.sub (continuousOn_const.mul continuousOn_id))
      intro a ha
      change 3 ≤ 5 - 10 * a ∧ 5 - 10 * a ≤ 4
      constructor <;> linarith [ha.1, ha.2]
    dsimp [c]
    apply ((continuousOn_const.div
      (continuousOn_const.sub (continuousOn_const.mul continuousOn_id)) ?_).mul
        hinner).div continuousOn_id
    · intro a ha
      change a ≠ 0
      linarith [ha.1]
    · intro a ha
      change 5 - 10 * a ≠ 0
      linarith [ha.2]
  have hw : IntervalIntegrable w volume (1 / 10) (1 / 3) := by
    apply ContinuousOn.intervalIntegrable
    rwa [Set.uIcc_of_le (by norm_num : (1 / 10 : ℝ) ≤ 1 / 3)]
  have hb : IntervalIntegrable b volume (1 / 10) (1 / 3) := by
    apply ContinuousOn.intervalIntegrable
    rwa [Set.uIcc_of_le (by norm_num : (1 / 10 : ℝ) ≤ 1 / 3)]
  have hwl : IntervalIntegrable w volume (1 / 10) (1 / 5) := by
    apply hw.mono_set
    rw [Set.uIcc_of_le (by norm_num : (1 / 10 : ℝ) ≤ 1 / 5),
      Set.uIcc_of_le (by norm_num : (1 / 10 : ℝ) ≤ 1 / 3)]
    intro a ha
    exact ⟨ha.1, le_trans ha.2 (by norm_num)⟩
  have hwr : IntervalIntegrable w volume (1 / 5) (1 / 3) := by
    apply hw.mono_set
    rw [Set.uIcc_of_le (by norm_num : (1 / 5 : ℝ) ≤ 1 / 3),
      Set.uIcc_of_le (by norm_num : (1 / 10 : ℝ) ≤ 1 / 3)]
    intro a ha
    exact ⟨le_trans (by norm_num) ha.1, ha.2⟩
  have hbl : IntervalIntegrable b volume (1 / 10) (1 / 5) := by
    apply hb.mono_set
    rw [Set.uIcc_of_le (by norm_num : (1 / 10 : ℝ) ≤ 1 / 5),
      Set.uIcc_of_le (by norm_num : (1 / 10 : ℝ) ≤ 1 / 3)]
    intro a ha
    exact ⟨ha.1, le_trans ha.2 (by norm_num)⟩
  have hbr : IntervalIntegrable b volume (1 / 5) (1 / 3) := by
    apply hb.mono_set
    rw [Set.uIcc_of_le (by norm_num : (1 / 5 : ℝ) ≤ 1 / 3),
      Set.uIcc_of_le (by norm_num : (1 / 10 : ℝ) ≤ 1 / 3)]
    intro a ha
    exact ⟨le_trans (by norm_num) ha.1, ha.2⟩
  have hc : IntervalIntegrable c volume (1 / 10) (1 / 5) := by
    apply ContinuousOn.intervalIntegrable
    rwa [Set.uIcc_of_le (by norm_num : (1 / 10 : ℝ) ≤ 1 / 5)]
  have hleft : Set.EqOn w (fun a => b a + c a)
      (Set.uIcc (1 / 10 : ℝ) (1 / 5 : ℝ)) := by
    intro a ha
    rw [Set.uIcc_of_le (by norm_num : (1 / 10 : ℝ) ≤ 1 / 5)] at ha
    dsimp [w, b, c]
    rw [jurkatRichertUpperLinearSieveFactor_integral_branch ha]
    ring
  have hright : Set.EqOn w b
      (Set.uIcc (1 / 5 : ℝ) (1 / 3 : ℝ)) := by
    intro a ha
    rw [Set.uIcc_of_le (by norm_num : (1 / 5 : ℝ) ≤ 1 / 3)] at ha
    dsimp [w, b]
    rw [jurkatRichertUpperLinearSieveFactor_base_branch ha]
  change (∫ a in (1 / 10 : ℝ)..1 / 3, w a) =
    (C / 5) * (Real.log 8 + jurkatRichertK / 2)
  calc
    (∫ a in (1 / 10 : ℝ)..1 / 3, w a) =
        (∫ a in (1 / 10 : ℝ)..1 / 5, w a) +
          ∫ a in (1 / 5 : ℝ)..1 / 3, w a :=
      (intervalIntegral.integral_add_adjacent_intervals hwl hwr).symm
    _ = (∫ a in (1 / 10 : ℝ)..1 / 5, b a + c a) +
          ∫ a in (1 / 5 : ℝ)..1 / 3, b a := by
      rw [intervalIntegral.integral_congr hleft,
        intervalIntegral.integral_congr hright]
    _ = ((∫ a in (1 / 10 : ℝ)..1 / 5, b a) +
          ∫ a in (1 / 10 : ℝ)..1 / 5, c a) +
          ∫ a in (1 / 5 : ℝ)..1 / 3, b a := by
      rw [intervalIntegral.integral_add hbl hc]
    _ = (∫ a in (1 / 10 : ℝ)..1 / 3, b a) +
          ∫ a in (1 / 10 : ℝ)..1 / 5, c a := by
      rw [← intervalIntegral.integral_add_adjacent_intervals hbl hbr]
      ring
    _ = (C / 5) * Real.log 8 +
          (Real.exp Real.eulerMascheroniConstant / 5) * jurkatRichertK := by
      rw [show (∫ a in (1 / 10 : ℝ)..1 / 3, b a) =
          (C / 5) * Real.log 8 by
            simpa [b, C] using jurkatRichertUpperLinearSieveFactor_base_integral,
        show (∫ a in (1 / 10 : ℝ)..1 / 5, c a) =
          (Real.exp Real.eulerMascheroniConstant / 5) * jurkatRichertK by
            simpa [c, C] using
              jurkatRichertUpperLinearSieveFactor_inner_correction_integral]
    _ = (C / 5) * (Real.log 8 + jurkatRichertK / 2) := by
      dsimp [C]
      ring

end MathlibNt.SieveTheory.SwitchingPrinciple
