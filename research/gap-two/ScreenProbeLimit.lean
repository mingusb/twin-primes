import ScreenThird

namespace GapTwo.Screen
open Strip Strip.Survivor Finset Filter Real Classical
open ArithmeticFunction hiding log
open scoped Topology
open MathlibNt.SieveTheory.BombieriVinogradov
open AnalyticNumberTheory.Sieve (unitResidues)
open MathlibNt.SieveTheory.LiuWeight AnalyticNumberTheory.LargeSieve.PanPrincipal
open GapTwo.Mirror
noncomputable section

open Strip.Survivor.Barrier (K V W)
open Strip.Triple (Y yp yl)

theorem subset_root : ∀ᶠ X : ℕ in atTop, corn X ⊆ Barrier.head X := by
  filter_upwards [cut 0,eventually_gt_atTop 1] with X c x
  have w := span_ok X
  have v : (width X:ℝ) ≤ span X := Nat.cast_le.mpr (by unfold span;omega)
  obtain ⟨a,b⟩ := c _ (w.trans v)
  exact panel_range_of a b x.le

theorem sift_tests {ε : ℝ} (e : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ u, bounded u →
      |hits (modulus (corn X)) (bound X) X u - quoteAt (corn X) (bound X) X u| ≤ ε * forecast X := by
  have z : 0 < limitCost 3 (ε/4) := by
    have := positive_c₂
    have := Thin.kpos
    unfold limitCost
    positivity
  filter_upwards [cap,payment 0 _ z,tests (by norm_num : (0:ℝ) ≤ 49/100)
    (by norm_num) 0 e,subset_root] with X c p g s u b
  simpa only [pow_zero,one_mul] using g (corn X) (bound X) (level (width X))
    ⌊root X⌋₊ s (fun q i => Nat.le_floor
      ((Barrier.head_iff (zero_le_one.trans (root_one X))).mp i).2.1)
    ((Nat.one_le_floor_iff _).mpr (root_one X)) c (p (width X) (span_ok X)) u b

def divPrice (X : ℕ) := ((primes X).card*W (root X)^2)/(W X * ((span X:ℝ)^2 * forecast X))

theorem span_pos (X : ℕ) : 0 < (span X:ℝ) := by
  unfold span width; positivity

theorem div_limit : Tendsto divPrice atTop (𝓝 (exp (-eulerMascheroniConstant))) := by
  have v := Barrier.W_limit.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have h := (Barrier.W_limit.comp root_top).pow 2
  have r := (Ordinary.band_limit.mul h).div
     ((v.mul (Chen.y_ratio.pow 2)).mul_const (2*c₂)) (by
       have := Thin.kpos
       have := positive_c₂
       positivity)
  have c := positive_c₂
  have d := Thin.kpos
  rw [one_mul,one_pow,mul_one,sq,mul_div_mul_left _ _ d.ne',Barrier.K,
    mul_div_cancel_left₀ _ (by positivity)] at r
  apply r.congr'
  filter_upwards [eventually_gt_atTop 1] with X x
  change ((primes X).card * log X / X) * (W (root X) * log (root X))^2 /
    (((W X * log X)*(log (Y X)/log X)^2)*(2*c₂)) = _
  rw [divPrice,forecast,show log (root X) = _ from Chen.elog X (1/(span X:ℝ))]
  have l := log_pos (Nat.one_lt_cast.mpr x : (1:ℝ)<X)
  have u := yl X
  have p : 0 < (X:ℝ) := Nat.cast_pos.mpr (by omega)
  have m := span_pos X
  field_simp

#print axioms subset_root
#print axioms sift_tests
#print axioms div_limit
end
end GapTwo.Screen
