import ScreenLink

namespace GapTwo.Screen
open Strip Strip.Survivor Finset Filter Real Classical
open ArithmeticFunction hiding log
open scoped Topology
open MathlibNt.SieveTheory.BombieriVinogradov
open AnalyticNumberTheory.Sieve (unitResidues)
open MathlibNt.SieveTheory.LiuWeight AnalyticNumberTheory.LargeSieve.PanPrincipal
open GapTwo.Mirror
noncomputable section

/-- A short numerical witness for the constant used in the threshold. -/
def shifted (n : ℕ) := (harmonic n:ℝ) - log ((n:ℝ)+1/2)

theorem decreasing : Antitone shifted := by
  apply antitone_nat_of_succ_le
  intro n
  have u : 0 < (n:ℝ)+1/2 := by positivity
  have g := Real.le_log_one_add_of_nonneg (by positivity : (0:ℝ) ≤ 1/((n:ℝ)+1/2))
  rw [show 2 * (1 / ((n:ℝ)+1/2)) / (1/((n:ℝ)+1/2)+2) = ((n:ℝ)+1)⁻¹ by
    field_simp;ring,show 1+1/((n:ℝ)+1/2) = ((n:ℝ)+1+1/2)/((n:ℝ)+1/2) by
    field_simp;ring,log_div (by positivity) u.ne'] at g
  rw [shifted,shifted,harmonic_succ]
  push_cast
  linarith only [g]

theorem shifted_upper (n : ℕ) : eulerMascheroniConstant ≤ shifted n := by
  apply le_of_tendsto tendsto_eulerMascheroniSeq
  filter_upwards [eventually_ge_atTop n] with m b
  refine le_trans ?_ (decreasing b)
  simp only [eulerMascheroniSeq,shifted]
  exact sub_le_sub_left (Real.log_le_log (by positivity) (by linarith)) _

theorem value_floor : 0.5614 < exp (-eulerMascheroniConstant) := by
  have g := shifted_upper 30
  have w : (harmonic 30:ℝ) < 3.995 := by norm_num
  rw [shifted] at g
  norm_num only [Nat.cast_ofNat] at g
  have h : -eulerMascheroniConstant > log 30.5 + 0.005 - 4 := by
    rw [show (61:ℝ)/2 = 30.5 by norm_num] at g
    linarith only [g,w]
  refine lt_trans ?_ (Real.exp_lt_exp.mpr h)
  rw [exp_sub,exp_add,exp_log (by norm_num),lt_div_iff₀ (exp_pos _)]
  have t := pow_le_pow_left₀ (exp_pos _).le Real.exp_one_lt_d9.le 4
  rw [Real.exp_one_pow,Nat.cast_ofNat] at t
  linarith only [t,Real.add_one_le_exp 0.005]

#print axioms shifted_upper
#print axioms value_floor
end
end GapTwo.Screen
