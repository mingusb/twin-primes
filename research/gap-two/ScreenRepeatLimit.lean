import ScreenRepeat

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

theorem span_upper : ∀ᶠ X : ℕ in atTop, (span X:ℝ) ≤ 33 * Drift.scale X := by
  filter_upwards [Drift.scale_limit.eventually (eventually_ge_atTop 16)] with X i
  have s := Nat.floor_le (by linarith : 0 ≤ 4*Drift.scale X)
  rw [span,width,depth]
  push_cast
  linarith only [s,i]

theorem over_logs (j : ℕ) :
    ∀ᶠ X : ℕ in atTop, (log X)^j ≤ root X := by
  have u : Tendsto (fun X : ℕ => Drift.scale X ^ 2 / log X) atTop (𝓝 0) := by
    simpa only [one_mul,add_zero,Function.comp_def,Drift.scale] using
      (Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero).comp log_top
  have r := u.const_mul (33*(j:ℝ))
  rw [mul_zero] at r
  filter_upwards [r.eventually (gt_mem_nhds zero_lt_one),span_upper,
    Drift.scale_limit.eventually (eventually_ge_atTop 0),eventually_gt_atTop 1] with X h a l x
  have p : 0 < (X:ℝ) := Nat.cast_pos.mpr (by omega)
  have t := log_pos (Nat.one_lt_cast.mpr x : (1:ℝ)<X)
  have b : 0 < root X := zero_lt_one.trans_le (root_one X)
  have e := span_pos X
  rw [←log_le_log_iff (by positivity) b,log_pow,root,edge,Chen.elog,one_div,
    mul_comm ((span X:ℝ)⁻¹),←div_eq_mul_inv,le_div_iff₀ e]
  rw [←mul_div_assoc,div_lt_iff₀ t,one_mul] at h
  change (j:ℝ) * Drift.scale X * span X ≤ log (Y X)
  have f := log_le_log p (Nat.cast_le.mpr (show X ≤ Y X by unfold Y;omega))
  linarith only [h,f,mul_le_mul_of_nonneg_left a (mul_nonneg (Nat.cast_nonneg (α:=ℝ) j) l)]

theorem dup_decay (j : ℕ) {ε : ℝ} (e : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, (log X)^j * (dup X).card ≤ ε * forecast X := by
  have f := positive_c₂
  filter_upwards [over_logs (j+3),root_top.eventually (eventually_ge_atTop 2),
    log_top.eventually (eventually_ge_atTop (4/(ε*c₂))),eventually_gt_atTop 1]
      with X r b l x
  have p : 0 < (X:ℝ) := Nat.cast_pos.mpr (by omega)
  have t := log_pos (Nat.one_lt_cast.mpr x : (1:ℝ)<X)
  have y : (Y X:ℝ) ≤ ((4*X:ℕ):ℝ) := Nat.cast_le.mpr (by unfold Y; omega)
  have q : 0 < (⌊root X⌋₊:ℝ) := Nat.cast_pos.mpr ((Nat.one_le_floor_iff _).mpr (root_one X))
  have v : (log X)^(j+3) ≤ 2 * ⌊root X⌋₊ := by linarith only [r,b,Nat.lt_floor_add_one (root X)]
  refine (mul_le_mul_of_nonneg_left (dup_bound x) (pow_nonneg t.le j)).trans ?_
  push_cast at y
  rw [div_le_iff₀ (by positivity)] at l
  rw [forecast]
  field_simp
  rw [pow_add] at v
  linarith only [mul_le_mul_of_nonneg_left y (show 0 ≤ log X ^ j * log X ^ 2 by positivity),
    mul_le_mul_of_nonneg_left v (show 0 ≤ ε*c₂*X by positivity),
    mul_le_mul_of_nonneg_left l (show 0 ≤ log X ^ j * log X ^ 2 * X by positivity)]

#print axioms span_upper
#print axioms over_logs
#print axioms dup_decay
end
end GapTwo.Screen
