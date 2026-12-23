import ScreenNet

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
variable {P : Finset ℕ} {D X a : ℕ} {ε : ℝ}

def limitCost (a : ℕ) (ε : ℝ) := 1 / ((K/2)^a * ε * c₂)

theorem charge_bound (l : D ≤ X) (s : P ⊆ Barrier.head X) (b : 1 ≤ a) (t : ℕ) :
    ((a:ℝ)^(t+1) * (W X)^a) * allowance P D X t ≤ (primes X).card := by
  have w := mul_le_mul_of_nonneg_right (trade l s b t) (Nat.cast_nonneg (α:=ℝ) (primes X).card)
  rw [one_mul] at w
  unfold allowance
  linarith only [w]

theorem large_enough (j : ℕ) (b : 1 ≤ a) (e : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ (P : Finset ℕ) (D t : ℕ), P ⊆ Barrier.head X → D ≤ X →
      limitCost a ε * (log X)^(a+j+1) ≤ (a:ℝ)^(t+1) →
      (log X)^j * allowance P D X t ≤ ε * forecast X := by
  have k := Thin.kpos
  have c := positive_c₂
  filter_upwards [Barrier.W_nat.eventually (lt_mem_nhds (by linarith : K/2 < K)),
    Ordinary.band_limit.eventually (gt_mem_nhds (by norm_num : (1:ℝ)<2)),
    eventually_gt_atTop 1] with X w census x P D t s l price
  have u : 0 < (X:ℝ) := Nat.cast_pos.mpr (by omega)
  have z := log_pos (Nat.one_lt_cast.mpr x : (1:ℝ) < X)
  have wp : 0 ≤ W X := (v01 (Thin.good (by positivity : 0 ≤ (X:ℝ)))).1
  have p : (primes X).card * log X ≤ 2 * X := ((div_lt_iff₀ u).mp census).le
  have h := (Thin.good (by positivity : 0 ≤ (X:ℝ))).sub s
  have nn : 0 ≤ allowance P D X t :=
    mul_nonneg (mul_nonneg (nonneg _ _) (Nat.cast_nonneg _)) (dropped h t)
  have core := charge_bound l s b t
  have v : (log X)^(j+1) ≤ ((a:ℝ)^(t+1) * (W X)^a) * (ε*c₂) := by
    unfold limitCost at price
    rw [one_div,inv_mul_le_iff₀ (by positivity)] at price
    apply le_of_mul_le_mul_left _ (pow_pos z a)
    have m := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity : 0 ≤ K/2) w.le a)
      (show 0 ≤ ε * c₂ * (a:ℝ)^(t+1) by positivity)
    rw [mul_pow] at m
    rw [add_assoc,pow_add] at price
    linarith only [m,price]
  rw [forecast,←mul_div_assoc,le_div_iff₀ (by positivity)]
  have r : (log X)^(j+1) * allowance P D X t ≤ (primes X).card * (ε*c₂) :=
    (mul_le_mul_of_nonneg_right v nn).trans
    (by rw [mul_right_comm]; exact mul_le_mul_of_nonneg_right core (mul_nonneg e.le c.le))
  rw [pow_succ] at r
  linarith only [mul_le_mul_of_nonneg_right r z.le,mul_le_mul_of_nonneg_right p (mul_nonneg e.le c.le)]

#print axioms charge_bound
#print axioms large_enough
end
end GapTwo.Screen
