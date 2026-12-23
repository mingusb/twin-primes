import LinearPlanner

namespace GapTwo.Linear
open Strip Strip.Survivor Finset Filter Real Classical
open ArithmeticFunction hiding log
open scoped Topology
open MathlibNt.SieveTheory.BombieriVinogradov
open AnalyticNumberTheory.Sieve (unitResidues)
open MathlibNt.SieveTheory.LiuWeight AnalyticNumberTheory.LargeSieve.PanPrincipal
open GapTwo.Mirror hiding hits short
open GapTwo.Screen
open Strip.Survivor.Barrier (K W V)
open GapTwo.Ladder Strip.Survivor.Ordinary
open Strip.Triple (Y yp yl y_top)
open MathlibNt.SieveTheory.LinearSieve MathlibNt.SieveTheory.SwitchingPrinciple
open AnalyticNumberTheory.Sieve (sieveProductPrimeFactors)
open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne
noncomputable section

theorem euler_ceiling : exp (-eulerMascheroniConstant) < 0.565 := by
  have l : log 96 = 5 * log 2 + log 3 := by
    rw [show (96:ℝ) = 2^5 * 3 by norm_num,log_mul (by positivity) (by positivity),log_pow]
    norm_num
  have a : 5.136 < (harmonic 95:ℝ) := by norm_num
  have u := eulerMascheroniSeq_lt_eulerMascheroniConstant 95
  norm_num only [eulerMascheroniSeq,Nat.cast_ofNat,show (95:ℝ)+1=96 by norm_num] at u
  have g : 0.571 < eulerMascheroniConstant := by
    linarith only [a,u,l,Real.log_two_lt_d9,Real.log_three_lt_d9]
  have e : 1 < 0.565 * exp 0.571 := by
    have w := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 0.571) 7
    norm_num [sum_range_succ,Nat.factorial] at w
    linarith only [w]
  rw [exp_neg,inv_lt_iff_one_lt_mul₀ (exp_pos _)]
  linarith only [e,exp_lt_exp.mpr g]

def benchmark (m : ℕ) := credit (size m) (1/2) / (slots m:ℝ)

/-- Of the odd complete grids with positive lower sieve factor,
three readings give the largest allowance in this normalization. -/
theorem peak {m : ℕ} (p : 2 ≤ m) (b : m ≠ 3) : benchmark m < 0.62777845 := by
  rcases eq_or_ne m 2 with y|z
  · subst m
    rw [benchmark,stated (by decide) (by decide)]
    norm_num [size,slots]
    linarith only [Real.log_two_lt_d9]
  have v : (10:ℝ) ≤ size m := by exact_mod_cast (by unfold size;omega : 10 ≤ size m)
  have u := jr1965f_le_one (show 1 ≤ (1/2:ℝ)*size m by linarith)
  have w : 0 < (slots m:ℝ) := by unfold slots;positivity
  have t : (size m:ℝ) = (slots m:ℝ)+1 := by unfold size slots;push_cast;ring
  rw [benchmark,credit,div_lt_iff₀ w]
  apply lt_of_le_of_lt (mul_le_of_le_one_right (by positivity) u)
  linarith only [t,v,mul_lt_mul_of_pos_right euler_ceiling (by linarith only [v] : 0 < (size m:ℝ))]

theorem three_value : benchmark 3 = 4*log 3/7 := by
  rw [benchmark,stated (by decide) (by decide)]
  norm_num [size,slots]

#print axioms euler_ceiling
#print axioms peak
#print axioms three_value
end
end GapTwo.Linear
