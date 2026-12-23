import ScreenTiltBound

namespace GapTwo.Screen
open Strip Strip.Survivor Finset Filter Real Classical
open ArithmeticFunction hiding log
open scoped Topology
open MathlibNt.SieveTheory.BombieriVinogradov
open AnalyticNumberTheory.Sieve (unitResidues)
open MathlibNt.SieveTheory.LiuWeight AnalyticNumberTheory.LargeSieve.PanPrincipal
open GapTwo.Mirror
noncomputable section

variable {k b m r : ℕ}

theorem bit_lower (b : ℕ) :
    ∀ᶠ X : ℕ in atTop, ∀ m, 0 < m → toCertify (span X) b ≤ m →
      netRead X m - (tolerance b + 1/log X) ≤ (Soft.twins X).card / forecast X := by
  filter_upwards [fold_bounds] with X h i a t
  exact (sub_le_sub_left (add_le_add_left ((fewest _ b i).1.mpr t) _) _).trans (h i a).1

theorem bit_both (b : ℕ) :
    ∀ᶠ X : ℕ in atTop, ∀ m, 0 < m → toMeasure (span X) b ≤ m →
      |netRead X m - (Soft.twins X).card / forecast X| ≤ tolerance b + 1/log X := by
  filter_upwards [fold_bounds] with X h i a t
  have q : toCertify (span X) b ≤ i := by unfold toMeasure at t;unfold toCertify;omega
  have j : excess X i ≤ tolerance b + 1/log X := add_le_add_left ((fewest _ b i).1.mpr q) _
  have u : loss X i ≤ tolerance b + 1/log X := add_le_add_left ((fewest _ b i).2.mpr t) _
  rw [abs_le]
  constructor <;> linarith only [j,u,(h i a).1,(h i a).2]

theorem bit_monotone (k : ℕ) (a : b ≤ r) : toMeasure k b ≤ toMeasure k r := by
  have t : loadBits k b ≤ loadBits k r :=
    (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr ((Nat.mul_le_mul_left (k^2)
      (Nat.pow_le_pow_right (by decide : 0 < 2) a)).trans (Nat.le_pow_clog (by decide)
        (k^2 * 2^r)))
  unfold toMeasure
  omega

theorem count_cost (k b : ℕ) (p : 1 ≤ k) :
    loadBits k b * log 2 ≤ 2 * log k + (b+1:ℝ)*log 2 := by
  have o := Real.log_two_gt_d9
  have v : 0 < (k:ℝ) := Nat.cast_pos.mpr p
  by_cases z : loadBits k b = 0
  · rw [z,Nat.cast_zero,zero_mul]
    exact add_nonneg (mul_nonneg (by norm_num) (log_natCast_nonneg k))
      (mul_nonneg (by positivity) (by linarith))
  have e : 2^(loadBits k b-1) < k^2 * 2^b := Nat.lt_of_not_ge fun h => by
    have l : loadBits k b ≤ loadBits k b - 1 :=
      (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr h
    omega
  have t := log_lt_log (by positivity : (0:ℝ) < 2^(loadBits k b-1))
    (show (2:ℝ)^(loadBits k b-1) < k^2 * 2^b by exact_mod_cast e)
  rw [log_pow,log_mul (by positivity) (by positivity),log_pow,log_pow,Nat.cast_sub (by omega)] at t
  push_cast at t
  linarith only [t]

#print axioms bit_lower
#print axioms bit_both
#print axioms bit_monotone
#print axioms count_cost
end
end GapTwo.Screen
