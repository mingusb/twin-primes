import LinearFloor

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

variable {m : ℕ} {b : ℝ}

theorem floor_at (p : 2 ≤ m)
    (c : b * ((2*m+1:ℕ):ℝ) < credit (2*m+2) (1/2)) :
    ∀ᶠ X : ℕ in atTop, b < (Soft.twins X).card / forecast X - response X m := by
  filter_upwards [threshold (by omega) c,eventually_ge_atTop 4] with X y x
  rw [identity x,lt_div_iff₀ (by positivity)]
  exact y

theorem three (c : b < 4 * log 3 / 7) :
    ∀ᶠ X : ℕ in atTop, b < (Soft.twins X).card / forecast X - response X 3 := by
  apply floor_at (by decide : 2 ≤ 3)
  rw [stated (by decide) (by decide)]
  norm_num at c ⊢
  linarith only [c]

theorem lower7 : (0.62777845:ℝ) < 4 * log 3 / 7 := by
  linarith only [Real.log_three_gt_d9]

theorem three_rule :
    ∀ᶠ X : ℕ in atTop, ∀ s : ℝ, s ≤ response X 3 →
      (s+0.62777845)*forecast X < (Soft.twins X).card := by
  filter_upwards [three lower7,eventually_gt_atTop 1] with X v x s a
  rw [←lt_div_iff₀ (Moving.positive x)]
  linarith only [a,v]

theorem three_goal (g : ∀ N : ℕ, ∃ X ≥ N, -0.62777845 ≤ response X 3) : Shared.Goal := by
  obtain ⟨t,z⟩ := eventually_atTop.mp three_rule
  intro N
  obtain ⟨X,x,h⟩ := g (N+t+2)
  refine Screen.force (by omega : N ≤ X) ?_
  simpa only [neg_add_cancel,zero_mul] using z X (by omega) _ h

theorem if_finitely_many (c : ¬ Shared.Goal) {s : ℝ} (v : s < 4 * log 3 / 7) :
    ∀ᶠ X : ℕ in atTop, response X 3 < -s := by
  unfold Shared.Goal at c
  push Not at c
  obtain ⟨N,n⟩ := c
  filter_upwards [three v,eventually_ge_atTop N] with X y x
  have w : Soft.twins X = ∅ := by
    refine eq_empty_of_forall_notMem fun p i => ?_
    obtain ⟨j,t⟩ := mem_filter.mp i
    have h := mem_filter.mp j
    exact n p (x.trans_lt (mem_Ioc.mp h.1).1) h.2 t
  rw [w,card_empty,Nat.cast_zero,zero_div] at y
  linarith only [y]

#print axioms floor_at
#print axioms three
#print axioms lower7
#print axioms three_rule
#print axioms three_goal
#print axioms if_finitely_many
end
end GapTwo.Linear
