import ScreenExtremal

namespace GapTwo.Screen
open Strip Strip.Survivor Finset Filter Real Classical
open ArithmeticFunction hiding log
open scoped Topology
open MathlibNt.SieveTheory.BombieriVinogradov
open AnalyticNumberTheory.Sieve (unitResidues)
open MathlibNt.SieveTheory.LiuWeight AnalyticNumberTheory.LargeSieve.PanPrincipal
open GapTwo.Mirror
noncomputable section

variable {b : ℕ} {s : ℝ}

theorem bit_goal (g : tolerance b < s)
    (p : ∀ N : ℕ, ∃ X ≥ N, ∃ m : ℕ, 0 < m ∧ toCertify (span X) b ≤ m ∧ s ≤ netRead X m) :
    Shared.Goal := by
  have z := (tendsto_const_nhds (x:=(1:ℝ))).div_atTop log_top
  obtain ⟨t,a⟩ := eventually_atTop.mp ((bit_lower b).and
    (z.eventually (gt_mem_nhds (sub_pos.mpr g))))
  intro N
  obtain ⟨X,x,m,u,l,e⟩ := p (N+t+2)
  obtain ⟨f,j⟩ := a X (by omega)
  have v := f m u l
  refine force (by omega : N ≤ X) ?_
  have o : (0:ℝ) < (Soft.twins X).card / forecast X := by linarith only [v,j,e]
  rwa [lt_div_iff₀ (Moving.positive (by omega : 1 < X)),zero_mul] at o

theorem limiting_goal (g : 0 < s) (m : ℕ → ℕ)
    (e : ∀ᶠ X : ℕ in atTop, few (span X) ≤ m X)
    (p : ∀ N : ℕ, ∃ X ≥ N, s ≤ netRead X (m X)) : Shared.Goal := by
  obtain ⟨t,a⟩ := eventually_atTop.mp ((short_limit m e).eventually (gt_mem_nhds g))
  intro N
  obtain ⟨X,x,u⟩ := p (N+t+2)
  have v := a X (by omega)
  have b : (0:ℝ) < (Soft.twins X).card / forecast X := by linarith only [u,v]
  rw [lt_div_iff₀ (Moving.positive (by omega : 1 < X)),zero_mul] at b
  exact force (by omega : N ≤ X) b

theorem limiting_failure (m : ℕ → ℕ) (e : ∀ᶠ X : ℕ in atTop, few (span X) ≤ m X)
    (b : ¬Shared.Goal) : Tendsto (fun X => netRead X (m X)) atTop (𝓝 0) := by
  apply (short_limit m e).congr'
  unfold Shared.Goal at b
  push Not at b
  obtain ⟨N,h⟩ := b
  filter_upwards [eventually_ge_atTop N] with X x
  have v : Soft.twins X = ∅ := by
    refine eq_empty_of_forall_notMem fun p t => ?_
    obtain ⟨a,g⟩ := mem_filter.mp t
    obtain ⟨i,r⟩ := mem_filter.mp a
    exact h p (x.trans_lt (mem_Ioc.mp i).1) r g
  simp [v]

theorem price_example :
    toCertify 1048576 10 = 38 ∧ toMeasure 1048576 10 = 75 ∧
    toCertify 1048576 12 = 39 ∧ toMeasure 1048576 12 = 78 := by decide

#print axioms bit_goal
#print axioms limiting_goal
#print axioms limiting_failure
#print axioms price_example
end
end GapTwo.Screen
