import LadderTwelve

namespace GapTwo.Ladder
open Strip Strip.Survivor Finset Filter Real Classical
open ArithmeticFunction hiding log
open scoped Topology
open MathlibNt.SieveTheory.BombieriVinogradov
open AnalyticNumberTheory.Sieve (unitResidues)
open MathlibNt.SieveTheory.LiuWeight AnalyticNumberTheory.LargeSieve.PanPrincipal
open GapTwo.Mirror hiding hits short
open GapTwo.Screen
open Strip.Survivor.Barrier (K W V)
noncomputable section

open Strip.Triple (Y yl)
variable {m : ℕ → ℕ}

theorem free : Tendsto price atTop (𝓝 0) := by
  have g : Tendsto (term length) atTop (𝓝 0) := by
    apply squeeze_zero (fun r => div_nonneg (pow_nonneg length_pos.le r) (Nat.cast_nonneg _))
      _ (tendsto_pow_atTop_nhds_zero_of_lt_one length_pos.le (by norm_num [length]))
    intro r
    exact div_le_self (pow_nonneg length_pos.le r) (Nat.one_le_cast.mpr (Nat.factorial_pos r))
  have v : Tendsto lossRatio atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _
        (tendsto_natCast_atTop_atTop (R:=ℝ)))
  simpa only [mul_zero,sub_zero,div_one] using! (g.const_mul ratio).div
    (tendsto_const_nhds.sub v) (by norm_num : (1:ℝ) - 0 ≠ 0)

def slots (m : ℕ) := 2*m+1
def size (m : ℕ) := 2*m+2
def capRow (m : ℕ) := 6*size m / 25 - 1

theorem slots_grow (d : Tendsto m atTop atTop) :
    Tendsto (fun X => (slots (m X):ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono
    (show ∀ X, m X ≤ slots (m X) by intro; unfold slots; omega) d)

theorem rows_grow (d : Tendsto m atTop atTop) :
    Tendsto (fun X => capRow (m X)) atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [d.eventually (eventually_ge_atTop (3*b+3))] with X x
  unfold capRow size; omega

theorem fee_limit (d : Tendsto m atTop atTop)
    (a : ∀ᶠ X : ℕ in atTop, size (m X) ≤ 2*station X) :
    Tendsto (fun X => fee X (size (m X)) / ((slots (m X):ℝ)*forecast X)) atTop
      (𝓝 (exp (-eulerMascheroniConstant))) := by
  have e : Tendsto (fun X => edge X (size (m X))) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ sky
    filter_upwards [a] with X x
    exact anti X (by unfold size;omega) x
  have b := (Barrier.W_limit.comp e).mul Ordinary.band_limit
  have h := (tendsto_const_nhds (x:=(1:ℝ))).add (slots_grow d).inv_tendsto_atTop
  have r := ((b.mul h).div Chen.y_ratio one_ne_zero).div_const (2*c₂)
  have c := positive_c₂
  rw [mul_one,add_zero,mul_one,div_one,Barrier.K,mul_div_cancel_left₀ _ (by positivity)] at r
  apply r.congr'
  filter_upwards [eventually_gt_atTop 1] with X x
  have i : 0 < (X:ℝ) := Nat.cast_pos.mpr (by omega)
  have l := log_pos (Nat.one_lt_cast.mpr x : (1:ℝ)<X)
  have y := yl X
  have s : 0 < (slots (m X):ℝ) := by unfold slots;positivity
  have v : (size (m X):ℝ) = (slots (m X):ℝ)+1 := by unfold slots size;push_cast;ring
  have w : 0 < (size (m X):ℝ) := by rw [v];positivity
  change ((W (edge X (size (m X))) * log (edge X (size (m X)))) *
    ((primes X).card * log X / X) * (1+(slots (m X):ℝ)⁻¹) / (log (Y X)/log X))/(2*c₂) = _
  rw [fee,forecast,show log (edge X (size (m X))) = _ from Chen.elog X (1/(size (m X):ℝ))]
  field_simp
  rw [v]
  ring

#print axioms free
#print axioms slots_grow
#print axioms rows_grow
#print axioms fee_limit
end
end GapTwo.Ladder
