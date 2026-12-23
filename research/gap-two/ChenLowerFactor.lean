import ChenNear

namespace GapTwo.Chen
open Strip Strip.Survivor Finset Filter Real Classical
open Strip.Triple Strip.Survivor.Ordinary
open scoped Topology
open MathlibNt.SieveTheory.LinearSieve MathlibNt.SieveTheory.SwitchingPrinciple
open AnalyticNumberTheory.Sieve (sieveProductPrimeFactors)
open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne
noncomputable section

def lowerRatio (X : ℕ) :=
  log (height (Y X) 0.499975) / log (edge X 0.1 + 1)

theorem lower_ratio :
    Tendsto lowerRatio atTop (𝓝 (0.499975 / 0.1)) := by
  have p : (0:ℝ) < 0.1 := by norm_num
  have s := tendsto_power p
  have c : Tendsto (fun N : ℕ => log ((N:ℝ)^(0.1:ℝ) + 1) / log N) atTop (𝓝 0.1) := by
    apply adjust _ s _ one_ne_zero
    · apply tendsto_const_nhds.congr'
      filter_upwards [eventually_gt_atTop 1] with N n
      have l := Real.log_pos (by exact_mod_cast n : 1 < (N:ℝ))
      rw [Real.log_rpow (by positivity),mul_div_cancel_right₀ _ l.ne']
    · exact tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) s
    have t := ((tendsto_const_nhds (x:=(1:ℝ))).div_atTop s).const_add 1
    rw [add_zero] at t
    apply t.congr'
    filter_upwards [s.eventually (eventually_gt_atTop 0)] with N n
    rw [add_div,div_self n.ne']
  apply (((height_ratio (by norm_num : (0:ℝ)<0.499975)).div c p.ne').comp y_top).congr'
  filter_upwards with X
  exact div_div_div_cancel_right₀ (yl X).ne' _ _

def lowerFactor (X : ℕ) (B : ℝ) :=
  jr1965f (lowerRatio X) - correction (Y X) 0.499975 B

theorem lower_limit (B : ℝ) :
    Tendsto (fun X => mass X 0.1 / forecast X * lowerFactor X B)
      atTop (𝓝 (exp (-eulerMascheroniConstant)/0.1 * jr1965f (0.499975/0.1))) := by
  have k := ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/3)).comp
    ((height_log (by norm_num : (0:ℝ)<0.499975)).comp y_top)).const_mul B
  have j := (continuousOn_jr1965f.continuousAt
    (Ioi_mem_nhds (by norm_num : (0:ℝ) < 0.499975/0.1))).tendsto.comp lower_ratio
  have t := (mass_ratio (by norm_num : (0:ℝ)<0.1)).mul (j.sub k)
  rw [mul_zero,sub_zero] at t
  exact t

theorem lower_main (B : ℝ) : ∀ᶠ X : ℕ in atTop,
    basePrice * forecast X ≤ mass X 0.1 * lowerFactor X B := by
  filter_upwards [(lower_limit B).eventually (lt_mem_nhds lower_constant),eventually_gt_atTop 1]
    with X r x
  rw [div_mul_eq_mul_div,lt_div_iff₀ (Moving.positive x)] at r
  exact r.le

#print axioms lower_limit
#print axioms lower_main
end
end GapTwo.Chen
