import SlideCredit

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

variable {a : ℕ → ℝ} {η : ℝ}

theorem lower (m : Motion a) (e : 0 < η) :
    ∀ᶠ X : ℕ in atTop, (gain (a X) - η*a X)*forecast X < crowd (a X) X := by
  let δ := min (η/13) (1/100)
  have d : 0 < δ := lt_min (by positivity) (by norm_num)
  have l : δ ≤ 1/100 := min_le_right _ _
  have b : 12*δ < η := by linarith only [e,(min_le_left (η/13) (1/100))]
  obtain ⟨B,r⟩ := rosser m d l
  have u := Real.exp_pos eulerMascheroniConstant
  filter_upwards [r,m.small,parameters m d l,norm_lower m d,eventually_gt_atTop 1,
    correction_small m d l (mul_pos u d) B] with X y z v q x t
  obtain ⟨p,h⟩ := z
  have f := Moving.positive x
  have g := band_gain p h
  have s := rebate p h d l v.2.2.1 v.2.2.2.1 t
  have j : 0 < gain (a X) - 9 * δ * a X := by
    linarith only [g.1,p,mul_le_mul_of_nonneg_right l p.le]
  have k : 0 ≤ Linear.expected X (4+a X) := by
    apply nonneg_of_mul_nonneg_right _ u
    exact le_trans (mul_nonneg (mul_nonneg (by linarith) (by positivity)) f.le) q
  have c : (1-δ)*(gain (a X) - 9*δ*a X)*forecast X ≤
      crowd (a X) X + δ*a X*forecast X := by
    refine le_trans ?_ y
    rw [←mul_le_mul_iff_right₀ (by positivity : 0 < 4+a X)]
    linarith only [mul_le_mul_of_nonneg_right q j.le,mul_le_mul_of_nonneg_right s k]
  linarith only [c,mul_le_mul_of_nonneg_right g.2 (mul_pos d f).le,
    mul_lt_mul_of_pos_right b (mul_pos p f),mul_pos (sq_pos_of_pos d) (mul_pos p f)]

theorem moving_floor (m : Motion a) :
    ∀ᶠ X : ℕ in atTop, 1.62186*a X*forecast X < crowd (a X) X := by
  have k : (1.6218601:ℝ) < gain 1 := by
    rw [gain,show (1:ℝ)+1/2 = 3/2 by norm_num,log_div (by norm_num) (by norm_num)]
    linarith only [log_three_gt_d9,log_two_lt_d9]
  filter_upwards [lower m (by norm_num : (0:ℝ)<0.0000001),m.small,eventually_gt_atTop 1]
    with X b y x
  have v := strictConcaveOn_log_Ioi.concaveOn.2 (Set.mem_Ioi.mpr (by norm_num : (0:ℝ)<1+1/2))
    (Set.mem_Ioi.mpr (by norm_num : (0:ℝ)<1)) y.1.le (sub_nonneg.mpr y.2) (by ring)
  simp only [smul_eq_mul,log_one,mul_zero,add_zero] at v
  rw [show a X*(1+1/2)+(1-a X)*1=1+a X/2 by ring] at v
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right ?_ (Moving.positive x).le) b
  unfold gain at k ⊢
  linarith only [v,mul_lt_mul_of_pos_right k y.1]

theorem near_zero (m : Motion a) (z : Tendsto a atTop (𝓝 0)) (e : 0 < η) :
    ∀ᶠ X : ℕ in atTop, (2-η)*a X*forecast X < crowd (a X) X := by
  filter_upwards [lower m (half_pos e),m.small,z.eventually (gt_mem_nhds (half_pos e)),
    eventually_gt_atTop 1] with X b y w x
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right ?_ (Moving.positive x).le) b
  have p := y.1
  have r := Real.log_le_sub_one_of_pos (by positivity : 0 < (1+a X/2)⁻¹)
  rw [Real.log_inv] at r
  have s : (1+a X/2)⁻¹ ≤ 1-a X/2+(a X)^2/4 := by
    rw [inv_le_iff_one_le_mul₀ (by positivity)]
    linarith only [pow_pos p 3]
  unfold gain
  linarith only [r,s,mul_lt_mul_of_pos_right w p]

#print axioms lower
#print axioms moving_floor
#print axioms near_zero
end
end GapTwo.Slide
