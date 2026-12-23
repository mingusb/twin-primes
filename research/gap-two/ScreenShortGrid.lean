import ScreenCutPrice

namespace GapTwo.Screen
open Strip Strip.Survivor Finset Filter Real Classical
open ArithmeticFunction hiding log
open scoped Topology
open MathlibNt.SieveTheory.BombieriVinogradov
open AnalyticNumberTheory.Sieve (unitResidues)
open MathlibNt.SieveTheory.LiuWeight AnalyticNumberTheory.LargeSieve.PanPrincipal
open GapTwo.Mirror
noncomputable section

def few (k : ℕ) := (3 * Nat.clog 2 (k^3)) / 2
def residual (X : ℕ) := 1/(span X:ℝ) + 1/log X

theorem span_top : Tendsto (fun X => (span X:ℝ)) atTop atTop := by
  refine tendsto_atTop_mono' _ ?_ order_growth
  filter_upwards with X
  exact Nat.cast_le.mpr (by unfold span order width; omega)

theorem few_ok (k : ℕ) (z : 1 < k) :
    0 < few k ∧ 3 * Nat.clog 2 (k^3) ≤ 2 * few k+1 := by
  have h := Nat.clog_pos (by decide : 1 < 2) (one_lt_pow₀ z (by decide : (3:ℕ) ≠ 0))
  unfold few
  omega

theorem few_cost (k : ℕ) (z : 1 < k) :
    few k * log 2 ≤ (9/2:ℝ)*log k+3/2*log 2 := by
  let r := Nat.clog 2 (k^3)
  have v : 0 < r := Nat.clog_pos (by decide : 1 < 2)
    (one_lt_pow₀ z (by decide : (3:ℕ) ≠ 0))
  have e : 2^(r-1) < k^3 := Nat.lt_of_not_ge fun h => by
    have l : r ≤ r - 1 := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr h
    omega
  have t := log_lt_log (by positivity : (0:ℝ) < 2^(r-1))
    (show (2:ℝ)^(r-1) < k^3 by exact_mod_cast e)
  rw [log_pow,log_pow,Nat.cast_sub (by omega)] at t
  push_cast at t
  have i : 2*(few k:ℝ) ≤ 3*(r:ℝ) := by
    exact_mod_cast (by change 2 * (3*r/2) ≤ 3*r;omega : 2 * few k ≤ 3*r)
  linarith only [t,mul_le_mul_of_nonneg_right i (log_pos (by norm_num : (1:ℝ)<2)).le]

theorem few_budget {k m : ℕ} (z : 1 < k) (q : few k ≤ m) :
    (k:ℝ)^2 / 2^((2*m+1)/3) ≤ 1/k := by
  have u := (few_ok _ z).2
  have l : k^3 ≤ 2^((2*m+1)/3) :=
    (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp (by omega)
  have v : 0 < (k:ℝ) := Nat.cast_pos.mpr (by omega)
  rw [div_le_div_iff₀ (by positivity) v,one_mul,←pow_succ]
  exact_mod_cast l

theorem short_err : ∀ᶠ X : ℕ in atTop, ∀ m, few (span X) ≤ m →
    |netRead X m - (Soft.twins X).card / forecast X| ≤ residual X := by
  filter_upwards [fold_bounds,span_top.eventually (eventually_gt_atTop 1)] with X t l m a
  have z := Nat.one_lt_cast.mp l
  have f := t m ((few_ok _ z).1.trans_le a)
  have h : loss X m ≤ residual X := add_le_add_left (few_budget z a) _
  have b : excess X m ≤ loss X m := add_le_add_left
    (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by omega : (2*m+1)/3 ≤ (4*m+1)/3))) _
  rw [abs_le]
  constructor <;> linarith only [b,h,f.1,f.2]

theorem short_limit (m : ℕ → ℕ) (e : ∀ᶠ X : ℕ in atTop, few (span X) ≤ m X) :
    Tendsto (fun X => netRead X (m X) - (Soft.twins X).card / forecast X) atTop (𝓝 0) := by
  have h : Tendsto residual atTop (𝓝 0) := by
    unfold residual
    have u := span_top.inv_tendsto_atTop.add log_top.inv_tendsto_atTop
    rw [add_zero] at u
    exact u.congr' (Eventually.of_forall fun X => by simp only [Pi.inv_apply,one_div])
  rw [tendsto_zero_iff_abs_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ h
  filter_upwards [short_err,e] with X g r
  exact g _ r

#print axioms span_top
#print axioms few_cost
#print axioms few_budget
#print axioms short_err
#print axioms short_limit
end
end GapTwo.Screen
