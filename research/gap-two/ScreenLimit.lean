import ScreenWindow

namespace GapTwo.Screen
open Strip Strip.Survivor Finset Filter Real Classical
open ArithmeticFunction hiding log
open scoped Topology
open MathlibNt.SieveTheory.BombieriVinogradov
open AnalyticNumberTheory.Sieve (unitResidues)
open MathlibNt.SieveTheory.LiuWeight AnalyticNumberTheory.LargeSieve.PanPrincipal
open GapTwo.Mirror
noncomputable section

open Strip.Triple (Y yp yl)

theorem center_limit : Tendsto centerScore atTop (𝓝 (exp (-eulerMascheroniConstant))) := by
  have b := (Barrier.W_limit.comp edge_growth).mul Ordinary.band_limit
  have h := (tendsto_const_nhds (x:=(1:ℝ))).add order_growth.inv_tendsto_atTop
  have r := ((b.mul h).div Chen.y_ratio one_ne_zero).div_const (2*c₂)
  have c := positive_c₂
  rw [mul_one,add_zero,mul_one,div_one,Barrier.K,mul_div_cancel_left₀ _ (by positivity)] at r
  apply r.congr'
  filter_upwards [eventually_gt_atTop 1] with X x
  have a : 0 < (X:ℝ) := Nat.cast_pos.mpr (by omega)
  have l := log_pos (Nat.one_lt_cast.mpr x : (1:ℝ)<X)
  have y := yl X
  have s : 0 < (order X:ℝ) := by unfold order;positivity
  have v : (width X:ℝ) = (order X:ℝ)+1 := by unfold width order;push_cast;ring
  have w : 0 < (width X:ℝ) := by rw [v];positivity
  change ((Barrier.W (edge X (width X)) * log (edge X (width X))) *
    ((primes X).card * log X / X) * (1+(order X:ℝ)⁻¹) / (log (Y X)/log X))/(2*c₂) = _
  rw [centerScore,fee,forecast,show log (edge X (width X)) = _ from Chen.elog X (1/(width X:ℝ))]
  field_simp
  rw [v]
  ring

theorem error_limit :
    Tendsto (fun X => (Soft.twins X).card / forecast X - floorScore X - centerScore X)
      atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε e
  filter_upwards [half_recover 0 (half_pos e),eventually_gt_atTop 1] with X h x
  have a := h (depth X) (by simpa using depth_ok X)
  rw [pow_zero,one_mul] at a
  have y := Moving.positive x
  have w : 1 ≤ (order X:ℝ) := Nat.one_le_cast.mpr (by unfold order;omega)
  have z : 0 < (order X:ℝ) := by linarith
  have i : (Soft.twins X).card / forecast X - floorScore X - centerScore X =
     (((order X:ℝ)*(Soft.twins X).card) - score X (depth X)) / ((order X:ℝ)*forecast X) := by
    rw [floorScore,centerScore,score,width]
    field_simp
    ring
  rw [Real.dist_eq,sub_zero,i,abs_div,abs_sub_comm,abs_of_pos (mul_pos z y),div_lt_iff₀ (mul_pos z y)]
  exact a.trans_lt ((mul_lt_mul_of_pos_right (half_lt_self e) y).trans_le
    (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left y.le w) e.le))

theorem limit :
    Tendsto (fun X => (Soft.twins X).card / forecast X - floorScore X)
      atTop (𝓝 (exp (-eulerMascheroniConstant))) := by
  simpa only [sub_add_cancel,zero_add] using error_limit.add center_limit

#print axioms center_limit
#print axioms error_limit
#print axioms limit
end
end GapTwo.Screen
