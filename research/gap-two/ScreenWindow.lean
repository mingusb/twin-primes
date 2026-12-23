import ScreenEuler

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

def depth (X : ℕ) := ⌊4*Drift.scale X⌋₊ + 1
def width (X : ℕ) := 2*depth X+2
def order (X : ℕ) := 2*depth X+1
def floorScore (X : ℕ) := 2 * circle X (depth X) / ((order X:ℝ)*forecast X)
def centerScore (X : ℕ) := fee X (width X) / ((order X:ℝ)*forecast X)

theorem depth_ok (X : ℕ) : 4 * Drift.scale X ≤ depth X := by
  rw [depth,Nat.cast_add,Nat.cast_one]
  exact (Nat.lt_floor_add_one _).le

theorem order_growth : Tendsto (fun X => (order X:ℝ)) atTop atTop := by
  refine tendsto_atTop_mono' _ ?_ (Drift.scale_limit.const_mul_atTop (by norm_num : (0:ℝ)<8))
  filter_upwards with X
  rw [order]
  push_cast
  linarith only [depth_ok X]

theorem thin_width : Tendsto (fun X => (width X:ℝ) / log (Y X)) atTop (𝓝 0) := by
  have j : Tendsto (fun X : ℕ => Drift.scale X / log X) atTop (𝓝 0) := by
    simpa [Function.comp_def,Drift.scale] using
      (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp log_top
  have f := (j.const_mul 8).add ((tendsto_const_nhds (x:=(4:ℝ))).div_atTop log_top)
  rw [mul_zero,add_zero] at f
  have b := f.div Chen.y_ratio one_ne_zero
  rw [zero_div] at b
  apply squeeze_zero' (Eventually.of_forall fun X => div_nonneg (Nat.cast_nonneg _) (yl X).le) _ b
  filter_upwards [eventually_gt_atTop 1,Drift.scale_limit.eventually (eventually_ge_atTop 0)] with X x y
  have t := log_pos (Nat.one_lt_cast.mpr x : (1:ℝ)<X)
  have u := yl X
  have r := Nat.floor_le (show 0 ≤ 4*Drift.scale X by positivity)
  simp only [Pi.div_apply,width,depth,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
  field_simp
  linarith only [r]

theorem edge_growth : Tendsto (fun X => edge X (width X)) atTop atTop := by
  have d := (tendsto_nhdsWithin_iff (s:=Set.Ioi 0)).mpr (And.intro thin_width
    (Eventually.of_forall (fun X : ℕ => show 0 < (width X:ℝ) / log (Y X) from
      div_pos (by unfold width;positivity) (yl X))))
  apply (tendsto_exp_atTop.comp d.inv_tendsto_nhdsGT_zero).congr'
  filter_upwards with X
  change exp ((width X:ℝ)/log (Y X))⁻¹ = _
  rw [edge,Chen.edge,Real.rpow_def_of_pos (Chen.yp0 X),inv_div,one_div,div_eq_mul_inv]

#print axioms depth_ok
#print axioms thin_width
#print axioms edge_growth
end
end GapTwo.Screen
