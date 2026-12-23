import LiftWorksheet

/-! Raising the order by any fixed number of steps cannot by itself
remove the analytic obstruction in the two-sum test. -/
namespace GapTwo.Lift
open Strip Finset Filter Real Classical
open ArithmeticFunction hiding log
open GapTwo.Moments
noncomputable section

theorem residual_increases {m j k : ℕ} (h : m < j) (l : j ≤ k) :
    residual m j ≤ residual m k := by
  induction m with
  | zero => simp [residual]
  | succ m ih =>
    rw [residual,residual]
    have a : (2:ℝ)^j ≤ 2^k := pow_le_pow_right₀ (by norm_num) l
    have p : (2:ℝ)^(m+1) ≤ 2^k := pow_le_pow_right₀ (by norm_num) (by omega)
    exact mul_le_mul (sub_le_sub_left (div_le_div_of_nonneg_left (by positivity)
      (by positivity) a) _) (ih (by omega)) (unit m (by omega : 0 < j)).1
      (sub_nonneg.mpr ((div_le_one (by positivity)).mpr p))

theorem debt_floor {m X : ℕ} {r : ℝ} (a : 0 ≤ r) (b : r ≤ 1) :
    ((Pool.survivors (m+1) X).card:ℝ) * (residual m (m+1) * r^(m+1+2)) ≤ debt m r X := by
  rw [←nsmul_eq_mul,←sum_const,debt]
  have z (p : ℕ) (_ : p ∈ primes X) (_ : p ∉ Pool.survivors (m+1) X) :
      0 ≤ (if (p+2).Prime then (0:ℝ) else residual m (cardFactors (p+2)-1) * r^(cardFactors (p+2)-1)) := by
    split
    · exact le_rfl
    next h => exact mul_nonneg (unit m (index h)).1 (pow_nonneg a _)
  refine (sum_le_sum ?_).trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) z)
  intro p v
  obtain ⟨_,l,u⟩ := mem_filter.mp v
  have g : ¬ (p+2).Prime := by
    intro w
    have := cardFactors_apply_prime w
    omega
  rw [if_neg g]
  exact mul_le_mul (residual_increases (by omega) (by omega))
    (pow_le_pow_of_le_one a b (by omega)) (pow_nonneg a _) (unit _ (index g)).1

theorem supply {k : ℕ} (p : 0 < k) : ∀ᶠ X : ℕ in atTop,
    0.32 * Drift.scale X ^ k * forecast X ≤ (4*(k:ℝ))^k * (Pool.survivors k X).card := by
  have t : Tendsto (fun X : ℕ => (Drift.scale X / 4)^k) atTop atTop :=
    (tendsto_pow_atTop p.ne').comp (Drift.scale_limit.atTop_div_const (by norm_num))
  filter_upwards [Pool.abundant p,t.eventually (eventually_ge_atTop (250*(k:ℝ)^k)),
    eventually_gt_atTop 1] with X g l x
  have u : 0.32*(Drift.scale X/4)^k ≤ 0.328*(Drift.scale X/4)^k-2*(k:ℝ)^k := by linarith only [l]
  have v := (mul_le_mul_of_nonneg_right u (Moving.positive x).le).trans g
  rw [div_pow] at v
  rw [mul_pow]
  field_simp at v
  linarith only [v]

#print axioms residual_increases
#print axioms debt_floor
#print axioms supply
end
end GapTwo.Lift
