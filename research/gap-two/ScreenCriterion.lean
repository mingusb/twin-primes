import ScreenLimit

namespace GapTwo.Screen
open Strip Strip.Survivor Finset Filter Real Classical
open ArithmeticFunction hiding log
open scoped Topology
open MathlibNt.SieveTheory.BombieriVinogradov
open AnalyticNumberTheory.Sieve (unitResidues)
open MathlibNt.SieveTheory.LiuWeight AnalyticNumberTheory.LargeSieve.PanPrincipal
open GapTwo.Mirror
noncomputable section

/-- A one-sided estimate sufficient for twin primes. The numerical margin is
illustrative. No distributional hypothesis is assumed in the asymptotic identity. -/
theorem margin : ∀ᶠ X : ℕ in atTop, -0.56 ≤ floorScore X →
    0.0014 * forecast X < (Soft.twins X).card := by
  filter_upwards [limit.eventually (lt_mem_nhds value_floor),eventually_gt_atTop 1] with X i x h
  rw [← lt_div_iff₀ (Moving.positive x)]
  linarith only [i,h]

theorem force {X N : ℕ} (a : N ≤ X) (u : 0 < ((Soft.twins X).card:ℝ)) :
    ∃ p > N, p.Prime ∧ (p+2).Prime := by
  obtain ⟨p,m⟩ := card_pos.mp (Nat.cast_pos.mp u)
  obtain ⟨b,g⟩ := mem_filter.mp m
  obtain ⟨e,s⟩ := mem_filter.mp b
  exact ⟨p,a.trans_lt (mem_Ioc.mp e).1,s,g⟩

theorem enough (g : ∀ N : ℕ, ∃ X ≥ N, -0.56 ≤ floorScore X) : Shared.Goal := by
  obtain ⟨t,z⟩ := eventually_atTop.mp margin
  intro N
  obtain ⟨X,x,h⟩ := g (N+t+2)
  exact force (by omega : N ≤ X) ((mul_pos (by norm_num) (Moving.positive (by omega : 1 < X))).trans
    (z X (by omega) h))

theorem small_margin {δ : ℝ} (j : ℕ) (d : 0 < δ)
    (g : ∀ N : ℕ, ∃ X ≥ N, ∃ m : ℕ, ((j:ℝ)+4)*Drift.scale X ≤ m ∧
      δ * forecast X ≤ (log X)^j * score X m) : Shared.Goal := by
  obtain ⟨t,z⟩ := eventually_atTop.mp (half_recover j (half_pos d))
  intro N
  obtain ⟨X,x,m,v,h⟩ := g (N+t+2)
  have a := z X (by omega) m v
  apply force (by omega : N ≤ X)
  by_contra! b
  have f : ((Soft.twins X).card:ℝ) = 0 := le_antisymm b (Nat.cast_nonneg _)
  rw [f,mul_zero,sub_zero] at a
  have p := mul_pos d (Moving.positive (by omega : 1 < X))
  linarith only [h,a,p,mul_le_mul_of_nonneg_left (le_abs_self (score X m))
    (pow_nonneg (log_natCast_nonneg X) j)]

theorem if_finite (b : ¬ Shared.Goal) :
    Tendsto floorScore atTop (𝓝 (-exp (-eulerMascheroniConstant))) := by
  apply limit.neg.congr'
  unfold Shared.Goal at b
  push Not at b
  obtain ⟨N,h⟩ := b
  filter_upwards [eventually_ge_atTop N] with X x
  have q : Soft.twins X = ∅ := by
    refine eq_empty_of_forall_notMem fun p m => ?_
    obtain ⟨a,v⟩ := mem_filter.mp m
    obtain ⟨i,t⟩ := mem_filter.mp a
    exact h p (x.trans_lt (mem_Ioc.mp i).1) t v
  simp [q]

#print axioms margin
#print axioms enough
#print axioms small_margin
#print axioms if_finite
end
end GapTwo.Screen
