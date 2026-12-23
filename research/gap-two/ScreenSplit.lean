import ScreenCircle

namespace GapTwo.Screen
open Strip Strip.Survivor Finset Filter Real Classical
open ArithmeticFunction hiding log
open scoped Topology
open MathlibNt.SieveTheory.BombieriVinogradov
open AnalyticNumberTheory.Sieve (unitResidues)
open MathlibNt.SieveTheory.LiuWeight AnalyticNumberTheory.LargeSieve.PanPrincipal
open GapTwo.Mirror
noncomputable section

variable {X k h : ℕ} {ε : ℝ}

theorem no_aliases (x : 2 ≤ X) (a : 0 < k) (u : 0 < h) (f : k ≤ h+1) :
    aliases X k h = ∅ := by
  refine eq_empty_of_forall_notMem fun p m => ?_
  obtain ⟨i,n⟩ := mem_filter.mp m
  obtain ⟨v,d⟩ := mem_filter.mp i
  have e := degree_bound x a v
  have j : cardFactors (p+2) - 1 = 0 := Nat.eq_zero_of_dvd_of_lt d (by omega)
  have w := cardFactors_pos_iff_one_lt.mpr (by omega : 1 < p+2)
  exact n (cardFactors_eq_one_iff_prime.mp (by omega))

theorem exact (x : 2 ≤ X) (a : 0 < k) (u : 0 < h) (f : k ≤ h+1)
    (t : ((rough X k).filter fun p => (p+2).Prime) = Soft.twins X) :
    ((rough X k).card:ℝ) + subtotal X k h = (h:ℝ) * (Soft.twins X).card := by
  rw [projection u,primary k h X t,no_aliases x a u f,card_empty,add_zero]

theorem scale_error (j : ℕ) (e : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ k h : ℕ, (2*(j:ℝ)+8)*Drift.scale X ≤ k → 0 < h →
      (log X)^j * |totalWave X k h - (h:ℝ)*((Soft.twins X).card + (aliases X k h).card)| ≤
        ε * forecast X := by
  filter_upwards [rough_census j e,eligible j] with X c t k h i p
  rw [totalWave,←Nat.cast_add,←primary k h X (t k i),←projection p,add_sub_add_right_eq_sub,
    abs_sub_comm]
  exact c k i

theorem recover (j : ℕ) (e : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ k h : ℕ, (2*(j:ℝ)+8)*Drift.scale X ≤ k → 0 < h → k ≤ h+1 →
      (log X)^j * |totalWave X k h - (h:ℝ)*(Soft.twins X).card| ≤ ε * forecast X := by
  filter_upwards [scale_error j e,big j 1,eventually_ge_atTop 2]
    with X c m x k h i p t
  have g := c k h i p
  rwa [no_aliases x (Nat.one_le_cast.mp (m k i)) p t,card_empty,Nat.cast_zero,add_zero] at g

#print axioms no_aliases
#print axioms exact
#print axioms scale_error
#print axioms recover
end
end GapTwo.Screen
