import ChenLower

namespace GapTwo.Chen
open Strip Strip.Survivor Finset Filter Real Classical
open Strip.Triple Strip.Survivor.Ordinary
open scoped Topology
open MathlibNt.SieveTheory.LinearSieve MathlibNt.SieveTheory.SwitchingPrinciple
open AnalyticNumberTheory.Sieve (sieveProductPrimeFactors)
open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne
open MathlibNt.SieveTheory.LiLiuPrereqWF.SmallRosser
noncomputable section

variable {a : ℝ} {X q : ℕ}

def depth (X q : ℕ) (a : ℝ) := (0.499975 - atLog X q) / a
def cap (X q : ℕ) := ⌊level X/q⌋₊ + 1
def pos (X q : ℕ) (a : ℝ) := upperRosserWeight (modulus (cutoff X a)) (cap X q)
def factor (s : ℝ) := jurkatRichertUpperLinearSieveFactor s + 0.000001

theorem depth_eq (p : 0 < q) (X : ℕ) (a : ℝ) :
    depth X q a = log (level X/q) / log (edge X a) := by
  rw [level,Real.log_div (ep X _).ne' (Nat.cast_ne_zero.mpr p.ne'),elog,elog,depth,atLog]
  have t := yl X
  rw [div_mul_eq_div_div_swap,sub_div _ _ (log (Y X)),mul_div_cancel_right₀ _ t.ne']

theorem upper_rosser (w : 0 < a) : ∀ᶠ X : ℕ in atTop, ∀ q : ℕ, 0 < q →
    1.5 ≤ depth X q a → depth X q a ≤ 4 → ∀ T : ℕ,
    (model T (good X a)).mainSum (pos X q a) ≤ factor (depth X q a) *
      sieveProductPrimeFactors (model T (good X a)) := by
  obtain ⟨c,d,u⟩ := dimension
  have lem := MathlibNt.SieveTheory.dimensionOneUpperRosserDensityFundamentalLemma_of_suzuki_allDepth
    jr1965Section13HatLayers jr1965Section13HatSourceContract sourceParameters_twelve_third_five
  obtain ⟨z₀,e⟩ := lem c 0.000001 (by linarith) (by norm_num)
  filter_upwards [(growth w).eventually (eventually_ge_atTop z₀),
    (growth w).eventually (eventually_ge_atTop 2)] with X z h
  intro q p l r T
  have cut : ∀ p ∈ (model T (good X a)).prodPrimes.primeFactors, (p:ℝ) ≤ edge X a := by
    rw [active]
    exact fun _ m => ((Barrier.head_iff (ep X a).le).mp m).2.1
  exact e _ _ _ _ z h (div_pos (ep X _) (Nat.cast_pos.mpr p)) (u T _) cut (depth_eq p X a)
    (by linarith) (by linarith)

theorem cap_cut (p : 0 < q) (w : 0 < a) (l : 1.5 ≤ depth X q a) :
    1 < cap X q ∧ ∀ b ∈ cutoff X a, b < cap X q := by
  have z := Real.one_lt_rpow (yp X) w
  change 1 < edge X a at z
  have k : edge X a ≤ level X/q := by
    rw [←Real.log_le_log_iff (ep X a) (div_pos (show 0 < level X from ep X _) (Nat.cast_pos.mpr p))]
    rw [depth_eq p X a] at l
    linarith [(le_div_iff₀ (Real.log_pos z)).mp l,Real.log_pos z]
  exact ⟨Nat.lt_succ_of_le (Nat.le_floor ((Nat.cast_one (R:=ℝ)).le.trans (z.le.trans k))),
    fun _ m => Nat.lt_succ_of_le (Nat.le_floor (((Barrier.head_iff (ep X a).le).mp m).2.1.trans k))⟩

def profile (t : ℝ) := jurkatRichertUpperLinearSieveFactor (5-10*t)

theorem factor_move {s : ℝ} (l : 1.66 ≤ s) (u : s + 0.00025 ≤ 4) :
    factor s ≤ 1.00016 * jurkatRichertUpperLinearSieveFactor (s+0.00025) := by
  have p : 0 < s := by linarith
  have x := jr1965F_pos (by linarith : 0 < s+0.00025)
  have d := upper_price p (by linarith) u
  have j := upper_price (u:=1) (by norm_num) (by linarith) u
  rw [jr1965F_eq_of_le_three (by norm_num),div_one] at j
  have b : 0.5 ≤ jr1965F (s+0.00025) := by
    have h := Real.one_le_exp_iff.mpr (lt_trans (by norm_num) Real.one_half_lt_eulerMascheroniConstant).le
    linarith only [j,h,mul_le_mul_of_nonneg_right u x.le]
  rw [factor,upper_delay p (by linarith),upper_delay (by linarith) u]
  apply le_of_mul_le_mul_left _ p
  linarith only [d,l,mul_le_mul_of_nonneg_right l (sub_nonneg.mpr b),b]

theorem profile_pos {t : ℝ} (h : 0.1 ≤ t) (k : t ≤ H) : 0 < profile t := by
  unfold H at k
  rw [profile,upper_delay (by linarith) (by linarith)]
  exact jr1965F_pos (by linarith)

def multiplier := exp (-eulerMascheroniConstant) / 0.1

theorem factor_price :
    ∀ᶠ X : ℕ in atTop, ∀ q ∈ medium X,
      factor (depth X q 0.1) * mass X 0.1 ≤
        1.00017 * multiplier * profile (atLog X q) * forecast X := by
  have p : 0 < multiplier := by unfold multiplier;positivity
  filter_upwards [(mass_ratio (by norm_num : (0:ℝ)<0.1)).eventually
    (gt_mem_nhds (show multiplier < 1.000001*multiplier by linarith)),eventually_gt_atTop 1]
    with X r x
  intro q j
  obtain ⟨_,h,k⟩ := band_mem.mp j
  have a := profile_pos h.le k
  have g := Moving.positive x
  rw [div_lt_iff₀ g] at r
  have e : 0 ≤ mass X 0.1 := mul_nonneg (cost_pos (good X 0.1)).le (Nat.cast_nonneg _)
  have b : factor (depth X q 0.1) ≤ 1.00016 * profile (atLog X q) := by
    unfold H at k
    rw [profile,show 5-10*atLog X q = depth X q 0.1 + 0.00025 by unfold depth;ring]
    apply factor_move <;> rw [depth] <;> norm_num <;> linarith
  refine (mul_le_mul b r.le e (by positivity)).trans ?_
  linarith only [mul_pos (mul_pos p a) g]

#print axioms upper_rosser
#print axioms cap_cut
#print axioms factor_move
#print axioms factor_price
end
end GapTwo.Chen
