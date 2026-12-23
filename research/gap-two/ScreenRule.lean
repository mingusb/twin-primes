import ScreenSigns

namespace GapTwo.Screen
open Strip Strip.Survivor Finset Filter Real Classical
open ArithmeticFunction hiding log
open scoped Topology
open MathlibNt.SieveTheory.BombieriVinogradov
open AnalyticNumberTheory.Sieve (unitResidues)
open MathlibNt.SieveTheory.LiuWeight AnalyticNumberTheory.LargeSieve.PanPrincipal
open GapTwo.Mirror
noncomputable section

/-- Uniform in the proposed lower bound. The exact comparison constant is
exp(-γ). The calculator uses an explicitly verified lower endpoint. -/
theorem worksheet : ∀ᶠ X : ℕ in atTop, ∀ s : ℝ, s ≤ floorScore X →
    (s+0.5614) * forecast X < (Soft.twins X).card := by
  filter_upwards [limit.eventually (lt_mem_nhds value_floor),eventually_gt_atTop 1] with X i x s h
  rw [←lt_div_iff₀ (Moving.positive x)]
  linarith only [i,h]

theorem crossing (g : ∀ N : ℕ, ∃ X ≥ N, -0.5614 ≤ floorScore X) : Shared.Goal := by
  obtain ⟨t,z⟩ := eventually_atTop.mp worksheet
  intro N
  obtain ⟨X,x,h⟩ := g (N+t+2)
  refine force (by omega : N ≤ X) ?_
  simpa only [neg_add_cancel,zero_mul] using z X (by omega) _ h

theorem eventually_admissible :
    ∀ᶠ X : ℕ in atTop, ((rough X (width X)).filter fun p => (p+2).Prime) = Soft.twins X := by
  filter_upwards [eligible 0] with X k
  refine k _ ?_
  rw [width]
  push_cast
  linarith only [depth_ok X]

theorem certificate :
    ∀ᶠ X : ℕ in atTop, ∀ (s : Span) (b : ℕ → Span),
       s.has (rough X (width X)).card →
       (∀ i < Nat.clog 2 (order X), (b i).has (signAt (order X) (counts X (width X)) i)) →
       (run s b (Nat.clog 2 (order X))).has (Soft.twins X).card := by
  filter_upwards [eventually_admissible,eventually_ge_atTop 2] with X e x s b p a
  have k : order X = width X - 1 := by unfold width order;omega
  rw [k] at a ⊢
  exact twin_range x (by unfold width;omega) e p a

#print axioms worksheet
#print axioms crossing
#print axioms eventually_admissible
#print axioms certificate
end
end GapTwo.Screen
