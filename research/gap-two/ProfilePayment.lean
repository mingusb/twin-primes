import ProfileWeights

namespace GapTwo.Profile
open Strip Strip.Survivor Finset Filter Real Classical
open GapTwo.Chen GapTwo.Moments GapTwo.Lift
open ArithmeticFunction hiding log
open scoped Topology
noncomputable section

theorem early_free {m k : ℕ} (p : 0 < m) (u : k ≤ m) (r : ℝ) :
    charge m r (assign m k) = 0 := by
  have e : 0 < assign m k ∧ assign m k ≤ m := by unfold assign;split <;> omega
  rw [charge,zero_after e.1 e.2,zero_mul,zero_div]

theorem pay {X m : ℕ} {t : ℝ} (w : 0 < Drift.scale X) (i : ℕ) :
    target X (m+1+i) * charge m (t/Drift.scale X) (assign m (m+1+i)) =
    0.34325 * fee m t i * resolution X := by
  rw [convert_fee w,target,assign,if_neg (by omega : m+1+i ≠ m),
    charge,Chen.penalty,←Nat.add_assoc (m+1) i 1,mul_comm]

theorem exact_payment {X m n : ℕ} {t : ℝ} (w : 0 < Drift.scale X) (p : 0 < m) :
    ∑ k ∈ range (m+1+n), target X k * charge m (t/Drift.scale X) (assign m k) =
    0.34325 * account m t n * resolution X := by
  rw [sum_range_add,sum_eq_zero,zero_add,account,Finset.mul_sum,Finset.sum_mul]
  · exact sum_congr rfl (fun i _ => pay w i)
  intro k u
  rw [early_free p (Nat.le_of_lt_succ (mem_range.mp u)),mul_zero]

theorem rounding {m X : ℕ} (p : 0 < m) {r : ℝ} (a : 0 ≤ r) (b : r ≤ 1)
    (x : 1 < X) (w : 0 < Drift.scale X) (k : ℕ) :
    (request X k:ℝ) * charge m r (assign m k) ≤
      target X k * charge m r (assign m k) + r := by
  have v : 0 < assign m k := by unfold assign;split <;> omega
  have f := Moving.positive x
  have z : 0 ≤ target X k := by unfold target;positivity
  have q := mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one z).le (charge_bounds a m v).1
  have h := (charge_bounds a m v).2.trans (pow_le_of_le_one a b v.ne')
  unfold request
  linarith only [q,h]

theorem small_price {X m : ℕ} {t : ℝ} (a : 0 < t) (p : 0 < m)
    (w : 0 < Drift.scale X) (x : 1 < X) (b : t/Drift.scale X ≤ 1)
    (v : m < depth X) (d : 4*(depth X:ℝ) ≤ Drift.scale X) :
    (∑ k ∈ range (depth X), (request X k:ℝ) *
      charge m (t/Drift.scale X) (assign m k)) ≤
    0.34325 * full m t * resolution X + t := by
  let n := depth X - (m+1)
  have g := exact_payment (n:=n) (t:=t) w p
  rw [show m+1+n = depth X by unfold n;omega] at g
  refine (sum_le_sum (fun k _ => rounding p (by positivity) b x w k)).trans ?_
  rw [sum_add_distrib,g,sum_const,card_range,nsmul_eq_mul]
  apply add_le_add
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (below_full a m n).le
      (by norm_num)) (div_nonneg (Moving.positive x).le w.le)
  rw [←mul_div_assoc,div_le_iff₀ w,mul_comm]
  exact mul_le_mul_of_nonneg_left (by linarith) a.le

#print axioms early_free
#print axioms pay
#print axioms exact_payment
#print axioms rounding
#print axioms small_price
end
end GapTwo.Profile
