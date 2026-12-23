import TwinCost

namespace GapTwo.Bill
open Strip Strip.Survivor Strip.Survivor.Ordinary Finset Filter Real Classical
open scoped Topology
noncomputable section

theorem paid : ∀ᶠ X : ℕ in atTop, cost X ≤ 2 * forecast X := by
  have p : 0 < Barrier.K := mul_pos (mul_pos (by norm_num) positive_c₂) (exp_pos _)
  have c := positive_c₂
  let A := Barrier.K/2
  have ap : 0 < A := half_pos p
  filter_upwards [Barrier.W_nat.eventually (lt_mem_nhds (half_lt_self p)),
    logX.eventually (eventually_ge_atTop (3/(2*c₂*A^9))),
    distribution (θ:=1/3) (by norm_num) (by norm_num) 12 zero_lt_one,
    eventually_ge_atTop 2] with X b k h x
  have l : 0 < log X := Real.log_pos (by exact_mod_cast (show 1 < X from x))
  have t : 0 ≤ tax X := by unfold tax;apply sum_nonneg;intros;positivity
  have g : A^9 * tax X ≤ log X ^ 9 := by
    have z := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ap.le b.le 9) t
    rw [mul_pow] at z
    linarith only [z,mul_le_mul_of_nonneg_right (budget X) (pow_nonneg l.le 9)]
  rw [div_le_iff₀ (by positivity)] at k
  have r : 3 * X / log X ^ 12 * tax X ≤ forecast X := by
    have j := mul_le_mul_of_nonneg_right k (pow_nonneg l.le 9)
    have i : 3 * tax X ≤ 2*c₂*log X^10 := by
      apply (mul_le_mul_iff_left₀ (show 0 < A^9 by positivity)).mp
      linarith only [j,g]
    rw [forecast,div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right i (show 0 ≤ (X:ℝ)*log X^2 by positivity)]
  rw [one_mul] at h
  rw [two_mul]
  exact (split x).trans (add_le_add h r)

theorem level : ∀ᶠ X : ℕ in atTop, (limitQ X 0.2:ℝ) ≤ (X:ℝ)^((1:ℝ)/3) := by
  filter_upwards [power_gap (C:=(4:ℝ)^(0.3:ℝ)) (by norm_num : (0.3:ℝ)<1/3),
    eventually_gt_atTop 0] with X g x
  have u := pow_le_pow_left₀ (Nat.cast_nonneg _)
    (height_le x (by norm_num : (0.2:ℝ)<1/2)) 2
  rw [limitQ,Nat.cast_pow]
  apply u.trans
  rw [←Real.rpow_mul_natCast (by positivity),scale_cast,
    show (1/4-0.2/2)*((2:ℕ):ℝ) = 0.3 by norm_num,
    Real.mul_rpow (by norm_num) (by positivity)]
  exact g

#print axioms paid
#print axioms level
end
end GapTwo.Bill
