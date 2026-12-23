import ScreenScale

namespace GapTwo.Screen
open Strip Strip.Survivor Finset Filter Real Classical
open ArithmeticFunction hiding log
open scoped Topology
open MathlibNt.SieveTheory.BombieriVinogradov
open AnalyticNumberTheory.Sieve (unitResidues)
open MathlibNt.SieveTheory.LiuWeight AnalyticNumberTheory.LargeSieve.PanPrincipal
open GapTwo.Mirror
noncomputable section

open Strip.Survivor.Barrier (K V W)
variable {a : ℕ} {θ ε : ℝ}

/-- The list of primes may change with the interval. Neither the list's size nor
its product enters the hypothesis. -/
theorem general (b : 1 ≤ a) (y : 0 ≤ θ) (u : θ < 1/2) (j : ℕ) (e : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ (P : Finset ℕ) (D t z : ℕ),
      P ⊆ Barrier.head X → (∀ q ∈ P, q ≤ z) → 1 ≤ z →
      ((D*z^(t+1):ℕ):ℝ) ≤ (X:ℝ)^θ →
      limitCost a (ε/5) * (log X)^(a+j+1) ≤ (a:ℝ)^(t+1) →
      (log X)^j * |net P D X - (Soft.twins X).card| ≤ ε * forecast X := by
  have v : 0 < ε/5 := by positivity
  obtain ⟨B,_,q⟩ := toll_control j
  filter_upwards [large_enough j b v,panel_range y u B,q _ v,overpayment j v,
    eventually_ge_atTop 2] with X m k f r x P D t z s p l d w
  obtain ⟨i,h⟩ := k _ d
  have g := m P D t s ((Nat.le_mul_of_pos_right D (Nat.pow_pos l)).trans i) w
  have t₁ := mul_le_mul_of_nonneg_left (ledger x s p l h i) (pow_nonneg (log_natCast_nonneg X) j)
  linarith only [g,f,r,t₁]

/-- Take a = 3 and choose t so that 3^(t+1) ≥ (log X)^(j+4) log log X. -/
theorem uniform (y : 0 ≤ θ) (u : θ < 1/2) (j : ℕ) (e : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ (P : Finset ℕ) (D t z : ℕ),
      P ⊆ Barrier.head X → (∀ q ∈ P, q ≤ z) → 1 ≤ z →
      ((D*z^(t+1):ℕ):ℝ) ≤ (X:ℝ)^θ →
      log (log X) * (log X)^(j+4) ≤ (3:ℝ)^(t+1) →
      (log X)^j * |net P D X - (Soft.twins X).card| ≤ ε * forecast X := by
  filter_upwards [general (by decide : 1 ≤ 3) y u j e,
    (Real.tendsto_log_atTop.comp log_top).eventually
      (eventually_ge_atTop (limitCost 3 (ε/5)))] with X g c P D t z h p l d w
  apply g P D t z h p l d
  rw [show (3:ℕ)+j+1 = j+4 by omega]
  norm_num only [Nat.cast_ofNat]
  exact (mul_le_mul_of_nonneg_right c (pow_nonneg (log_natCast_nonneg X) _)).trans w

#print axioms general
#print axioms uniform
end
end GapTwo.Screen
