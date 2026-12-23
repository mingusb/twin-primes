import ChenExponential

namespace GapTwo.Chen
open Strip Strip.Survivor Finset Filter Real Classical
open Strip.Triple
open ArithmeticFunction hiding log
open GapTwo.Lift GapTwo.Moments
noncomputable section

theorem fee_pos {t : ℝ} (a : 0 < t) (m i : ℕ) : 0 < fee m t i := by
  have g : 0 < gain m := zero_lt_one.trans_le (gain_ge _)
  have p : 0 < Lift.residual m (m+1) := by
    rw [show Lift.residual m (m+1) = gain m / 2^tri m from (eq_div_iff (by positivity)).mpr (lead m)]
    positivity
  have q := p.trans_le (residual_increases (by omega) (show m+1 ≤ m+1+(i+1) by omega))
  have h := Nat.factorial_pos (m+1+i)
  unfold fee penalty
  positivity

theorem below_full {t : ℝ} (p : 0 < t) (m n : ℕ) :
    account m t n < full m t := by
  have g := summation m t
  have k : account m t (n+1) ≤ full m t :=
    (g.summable.sum_le_tsum (range (n+1)) (fun i _ => (fee_pos p m i).le)).trans_eq g.tsum_eq
  apply lt_of_lt_of_le _ k
  unfold account
  rw [sum_range_succ]
  exact lt_add_of_pos_right _ (fee_pos p m n)

theorem finite_price {t : ℝ} (p : 0 < t) (m n : ℕ) :
    ∀ᶠ X : ℕ in atTop, 0.34325 * account m t n * resolution X <
       debt m (t/Drift.scale X) X / gain m :=
  all_charges p.le (mul_lt_mul_of_pos_left (below_full p m n) (by norm_num))

theorem first_full (t : ℝ) : full 1 t = t * (exp t - exp (t/2) - t/2) := by
  rw [full,leading_term]
  norm_num [generator,tri]
  ring

theorem first_five :
    0.0196843 < 0.34325 * account 1 (1/2) 5 := by
  norm_num [account,fee,penalty,sum_range_succ,Lift.residual,gain,Nat.factorial]

theorem first_ten :
    0.019684675944 < 0.34325 * account 1 (1/2) 10 := by
  norm_num [account,fee,penalty,sum_range_succ,Lift.residual,gain,Nat.factorial]

#print axioms fee_pos
#print axioms below_full
#print axioms finite_price
#print axioms first_full
#print axioms first_five
#print axioms first_ten
end
end GapTwo.Chen
