import SlideStage

namespace GapTwo.Slide
open Strip Strip.Survivor Finset Filter Real Classical
open ArithmeticFunction hiding log
open scoped Topology
open Strip.Survivor.Ordinary
open Strip.Triple (Y yp yl y_top)
open Wu2004MeanValue MathlibNt.SieveTheory.LinearSieve
open GapTwo.Screen
open GapTwo.Linear (rad baseSet kept)
open Strip.Triple (atLog)
open GapTwo.Quartic
open MathlibNt.SieveTheory.BombieriVinogradov
open MathlibNt.SieveTheory.LiuWeight AnalyticNumberTheory.LargeSieve.PanPrincipal
open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne
open MathlibNt.SieveTheory.SwitchingPrinciple
open GapTwo.Linear (expected payoff depthAt weights)
noncomputable section

variable {a : ℕ → ℝ} {δ : ℝ}

theorem radius_growth (m : Motion a) :
    Tendsto (fun X => rad X (4+a X)) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ (Chen.growth (by norm_num : (0:ℝ)<1/5))
  filter_upwards [m.small] with X z
  exact Real.rpow_le_rpow_of_exponent_le (yp X).le
    (one_div_le_one_div_of_le (by linarith only [z.1] : 0 < 4+a X) (by linarith only [z.2]))

theorem norm_limit (m : Motion a) :
    Tendsto (fun X => expected X (4+a X) / ((4+a X)*forecast X)) atTop
      (𝓝 (exp (-eulerMascheroniConstant))) := by
  have b := positive_c₂
  have t := (Barrier.W_limit.comp (radius_growth m)).div Chen.y_ratio one_ne_zero
  have e := (t.mul band_limit).div_const (2*c₂)
  rw [div_one,mul_one,Barrier.K] at e
  convert e.congr' _ using 2
  · field_simp
  filter_upwards [eventually_gt_atTop 1,m.small] with X x u
  have h := u.1
  have y := yl X
  have r := Real.log_pos (Nat.one_lt_cast.mpr x : (1:ℝ)<X)
  have d : 0 < (X:ℝ) := Nat.cast_pos.mpr (by omega)
  simp only [Pi.div_apply,Function.comp_apply,Linear.expected,rad,Chen.elog,forecast]
  field_simp

theorem norm_lower (m : Motion a) (d : 0 < δ) :
    ∀ᶠ X : ℕ in atTop, (1-δ) * (4+a X) * forecast X ≤
      exp eulerMascheroniConstant * expected X (4+a X) := by
  have t := (norm_limit m).const_mul (exp eulerMascheroniConstant)
  rw [←Real.exp_add,add_neg_cancel,Real.exp_zero] at t
  filter_upwards [m.small,t.eventually (lt_mem_nhds (sub_lt_self _ d)),
    eventually_gt_atTop 1] with X h z x
  have p := h.1
  have r := Moving.positive x
  rw [←mul_div_assoc,lt_div_iff₀ (by positivity)] at z
  linarith only [z]

theorem noise (m : Motion a) (d : 0 < δ) (l : δ ≤ 1/100) :
    ∀ᶠ X : ℕ in atTop, ∀ P, Tail.Good P →
      |Chen.noise X 1 P (lowerRosserWeight (modulus P) (levelAt δ a X))| ≤
        δ*a X*forecast X := by
  obtain ⟨B,t,w⟩ := Mirror.toll_control 1
  filter_upwards [cap m d l t,w δ d,(wide_one m).eventually (eventually_ge_atTop 1),
    eventually_gt_atTop 1] with X q k v x P h
  have u := Real.log_pos (Nat.one_lt_cast.mpr x : (1:ℝ)<X)
  rw [pow_one] at k
  refine le_trans (Linear.cap_noise h _ (lowerRosserWeight_hasLowerLevelSupport _ _)
    (abs_lowerRosserWeight_le_one _ _) q) ?_
  rw [←mul_le_mul_iff_right₀ u]
  linarith only [k,mul_le_mul_of_nonneg_right v (mul_pos d (Moving.positive x)).le]

#print axioms radius_growth
#print axioms norm_limit
#print axioms norm_lower
#print axioms noise
end
end GapTwo.Slide
