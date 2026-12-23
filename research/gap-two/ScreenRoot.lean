import ScreenSupply

namespace GapTwo.Screen
open Strip Strip.Survivor Finset Filter Real Classical
open ArithmeticFunction hiding log
open scoped Topology
open MathlibNt.SieveTheory.BombieriVinogradov
open AnalyticNumberTheory.Sieve (unitResidues)
open MathlibNt.SieveTheory.LiuWeight AnalyticNumberTheory.LargeSieve.PanPrincipal
open GapTwo.Mirror
noncomputable section

open Strip.Triple (Y yp)
variable {k X j : ℕ}

def level (k : ℕ) := ⌊(15/32:ℝ) * k⌋₊
def edge (X k : ℕ) := Chen.edge X (1/(k:ℝ))
def panel (X k : ℕ) := Barrier.head (edge X k)
def rough (X k : ℕ) := admitted (modulus (panel X k)) X
def fee (X k : ℕ) := (primes X).card * Barrier.W (edge X k)

theorem payment (j : ℕ) (C : ℝ) (p : 0 < C) :
    ∀ᶠ X : ℕ in atTop, ∀ k : ℕ, (2*(j:ℝ)+8)*Drift.scale X ≤ k →
      C * (log X)^(3+j+1) ≤ (3:ℝ)^(level k+1) := by
  filter_upwards [eventually_gt_atTop 1,Drift.scale_limit.eventually
    (eventually_ge_atTop (10 * |log C|))] with X x t k h
  have u := log_pos (Nat.one_lt_cast.mpr x : (1:ℝ) < X)
  have v : (15/32:ℝ) * k < (level k:ℝ)+1 := Nat.lt_floor_add_one _
  have w := mul_lt_mul_of_pos_left Real.log_three_gt_d9
    (show 0 < (level k:ℝ)+1 by positivity)
  have g : 0 ≤ Drift.scale X := by linarith only [t,abs_nonneg (log C)]
  rw [←log_le_log_iff (by positivity) (by positivity),log_mul p.ne' (by positivity),
    log_pow,log_pow]
  push_cast
  change log C + (3+j+1:ℝ)*Drift.scale X ≤ _
  linarith only [h,t,v,w,le_abs_self (log C),g,mul_nonneg (Nat.cast_nonneg j) g]

theorem big (j : ℕ) (C : ℝ) :
    ∀ᶠ X : ℕ in atTop, ∀ k : ℕ, (2*(j:ℝ)+8)*Drift.scale X ≤ k → C ≤ k := by
  filter_upwards [Drift.scale_limit.eventually (eventually_ge_atTop (|C|+1))] with X x k h
  have t : 0 ≤ Drift.scale X := by linarith [abs_nonneg C]
  linarith only [h,x,t,le_abs_self C,mul_nonneg (Nat.cast_nonneg j) t]

theorem cut (j : ℕ) :
    ∀ᶠ X : ℕ in atTop, ∀ k : ℕ, (2*(j:ℝ)+8)*Drift.scale X ≤ k →
      1 ≤ edge X k ∧ edge X k ^ (level k + 1) ≤ (X:ℝ)^((49:ℝ)/100) := by
  filter_upwards [big j 100,eventually_gt_atTop 1,Chen.y_ratio.eventually
    (gt_mem_nhds (by norm_num : (1:ℝ)<1.01))] with X d x r k h
  have u := log_pos (Nat.one_lt_cast.mpr x : (1:ℝ) < X)
  have a := d k h
  have b : 0 < (k:ℝ) := by linarith
  have l := (div_lt_iff₀ u).mp r
  have z := Nat.floor_le (show 0 ≤ (15/32:ℝ)*k by positivity)
  have g : (level k:ℝ)+1 ≤ 0.48*k := by unfold level; linarith
  have w := Chen.ep X (1/(k:ℝ))
  refine ⟨Real.one_le_rpow (yp X).le (by positivity),?_⟩
  rw [edge,←log_le_log_iff (by positivity) (by positivity),log_pow,Chen.elog,
    log_rpow (by positivity)]
  push_cast
  rw [one_div,←mul_assoc,←div_eq_mul_inv]
  refine (mul_le_mul ((div_le_iff₀ b).mpr g) l.le (log_natCast_nonneg _) (by norm_num)).trans ?_
  linarith only [u]

#print axioms payment
#print axioms big
#print axioms cut
end
end GapTwo.Screen
