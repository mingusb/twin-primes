import LadderWindow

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

theorem five : price 5 < 0.005001 := by
  norm_num [price,term,lossRatio,length,ratio,Nat.factorial]

theorem twelve : 0.5809 < offset 12 5 := by
  have v := Screen.value_floor
  have a := five
  norm_num [offset]
  linarith only [mul_lt_mul_of_pos_left (by linarith only [a] : (0.994999:ℝ) < 1-price 5) (exp_pos (-eulerMascheroniConstant)),v]

theorem twelve_rule :
    ∀ᶠ X : ℕ in atTop, -0.58 ≤ response X 12 →
      0.0009 * forecast X < (Soft.twins X).card := by
  filter_upwards [lower (by decide : 2 ≤ 5) (m:=12) (by decide) twelve,
    eventually_gt_atTop 1] with X w x g
  rw [←lt_div_iff₀ (Moving.positive x)]
  linarith only [w,g]

theorem twelve_goal (g : ∀ N : ℕ, ∃ X ≥ N, -0.58 ≤ response X 12) : Shared.Goal :=
  implication (by decide : 2 ≤ 5) (by decide) (lt_trans (by norm_num) twelve) g

#print axioms five
#print axioms twelve
#print axioms twelve_rule
#print axioms twelve_goal
end
end GapTwo.Ladder
