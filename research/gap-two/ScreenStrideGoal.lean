import ScreenStrideBounds

namespace GapTwo.Screen
open Strip Strip.Survivor Finset Filter Real Classical
open ArithmeticFunction hiding log
open scoped Topology
open MathlibNt.SieveTheory.BombieriVinogradov
open AnalyticNumberTheory.Sieve (unitResidues)
open MathlibNt.SieveTheory.LiuWeight AnalyticNumberTheory.LargeSieve.PanPrincipal
open GapTwo.Mirror
noncomputable section

variable {m X : ℕ} (s : Stride m)
namespace Stride

def surcharge (X : ℕ) :=
  if span X ≤ s.len+1 then 0 else s.overCost X

theorem actual_upper : ∀ᶠ X : ℕ in atTop, ∀ m : ℕ, ∀ s : Stride m,
    s.earned X / forecast X - s.surcharge X ≤ (Soft.twins X).card / forecast X := by
  filter_upwards [all_bounds,subset_root,eventually_ge_atTop 2] with X h t x m a
  rw [surcharge]
  split
  next b =>
    have z : shadow X a.len = 0 := by
      rw [shadow,no_aliases x (Nat.cast_pos.mp (span_pos X)) a.len_pos b,card_empty,Nat.cast_zero]
    rw [sub_zero]
    exact div_le_div_of_nonneg_right (sub_nonpos.mp (z ▸ (a.cost t).2))
      (Moving.positive (by omega : 1 < X)).le
  exact (h _ a).1

theorem combined_goal
    (p : ∀ N : ℕ, ∃ X ≥ N, ∃ m : ℕ, ∃ s : Stride m, s.surcharge X < s.earned X / forecast X) :
    Shared.Goal := by
  obtain ⟨t,z⟩ := eventually_atTop.mp actual_upper
  intro N
  obtain ⟨X,x,m,v,i⟩ := p (N+t+2)
  have b := (sub_pos.mpr i).trans_le (z X (by omega) m v)
  rw [lt_div_iff₀ (Moving.positive (by omega : 1 < X)),zero_mul] at b
  exact force (by omega : N ≤ X) b

theorem six : ∀ i ∈ ({1,2,3,4,6,12}:Finset ℕ),
    ∃ a : Mix 6, a.capped (11+i) ((i:ℝ)/12) := by
  intro i h
  have z : 0 < i ∧ i ∣ 2*6 := by
    simp only [mem_insert,mem_singleton] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have h := (price_exact (by decide : 0 < 6) z.1).mpr z.2
  rw [show 2*6+i-1=11+i by omega] at h
  norm_num at h
  exact h
end Stride

#print axioms Stride.actual_upper
#print axioms Stride.combined_goal
#print axioms Stride.six
end
end GapTwo.Screen
