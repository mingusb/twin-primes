import ScreenRoot

namespace GapTwo.Screen
open Strip Strip.Survivor Finset Filter Real Classical
open ArithmeticFunction hiding log
open scoped Topology
open MathlibNt.SieveTheory.BombieriVinogradov
open AnalyticNumberTheory.Sieve (unitResidues)
open MathlibNt.SieveTheory.LiuWeight AnalyticNumberTheory.LargeSieve.PanPrincipal
open GapTwo.Mirror
noncomputable section

variable {k X j : ℕ} {ε : ℝ}
open Strip.Triple (Y yp)

theorem panel_range_of (e : 1 ≤ edge X k) (z : edge X k ^ (level k + 1) ≤ (X:ℝ)^((49:ℝ)/100))
    (x : 1 ≤ X) : panel X k ⊆ Barrier.head X := by
  have p : 1 ≤ (X:ℝ) := Nat.one_le_cast.mpr x
  have u : edge X k ≤ (X:ℝ) :=
    (le_self_pow₀ e (by omega : level k + 1 ≠ 0)).trans
      (z.trans (rpow_le_self_of_one_le p (by norm_num)))
  intro q m
  obtain ⟨g,l,r⟩ := (Barrier.head_iff (zero_le_one.trans e)).mp m
  exact (Barrier.head_iff (by positivity)).mpr ⟨g,l.trans u,r⟩

theorem rough_census (j : ℕ) (e : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ k : ℕ, (2*(j:ℝ)+8)*Drift.scale X ≤ k →
      (log X)^j * |((rough X k).card:ℝ) - fee X k| ≤ ε * forecast X := by
  have z : 0 < limitCost 3 (ε/2/5) := by
    have := positive_c₂
    have := Thin.kpos
    unfold limitCost
    positivity
  filter_upwards [cut j,payment j _ z,estimate (by norm_num : (0:ℝ) ≤ 49/100)
    (by norm_num) j e,eventually_ge_atTop 1] with X y p g x k h
  obtain ⟨u,v⟩ := y k h
  have r := Nat.floor_le (zero_le_one.trans u)
  exact g (panel X k) (level k) ⌊edge X k⌋₊ (panel_range_of u v x) (fun q i =>
    Nat.le_floor ((Barrier.head_iff (zero_le_one.trans u)).mp i).2.1)
    ((Nat.one_le_floor_iff _).mpr u) ((pow_le_pow_left₀ (by positivity) r _).trans v) (p k h)

theorem eligible (j : ℕ) :
    ∀ᶠ X : ℕ in atTop, ∀ k : ℕ, (2*(j:ℝ)+8)*Drift.scale X ≤ k →
      ((rough X k).filter fun p => (p+2).Prime) = Soft.twins X := by
  filter_upwards [cut j,eventually_ge_atTop 1] with X g x k h
  exact retain (panel_range_of (g k h).1 (g k h).2 x)

#print axioms rough_census
#print axioms eligible
end
end GapTwo.Screen
