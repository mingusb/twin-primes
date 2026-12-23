import ChenEnclosure

namespace GapTwo.Chen
open Strip Strip.Survivor Finset Filter Real Classical
open Strip.Triple
open ArithmeticFunction hiding log
open GapTwo.Lift GapTwo.Moments
noncomputable section

/-- Use the previous term so that one more pair takes a constant
number of rational operations, including for high orders. -/
theorem next_term {m k : ℕ} (p : m ≤ k) (t : ℝ) :
    term m t (k+1) = term m t k * t * (2^(k+1)-1) /
      ((2^(k+1)-2^m)*((k+1:ℕ):ℝ)) := by
  have a := Lift.shift m (k+1)
  rw [Lift.residual,pow_succ (2:ℝ) m,pow_succ (2:ℝ) (k+1)] at a
  have s : 0 < (2:ℝ)^(k+1)-2^m := sub_pos.mpr (pow_lt_pow_right₀ (by norm_num) (by omega))
  have u : Lift.residual m (k+1+1) = Lift.residual m (k+1)*(2^(k+1)-1)/(2^(k+1)-2^m) := by
    field_simp at a ⊢
    linarith only [a]
  rw [term,term,u,Nat.factorial_succ,Nat.cast_mul,pow_succ t (k+1)]
  have g : 0 < gain m := zero_lt_one.trans_le (gain_ge _)
  have h : (0:ℝ) < k.factorial := Nat.cast_pos.mpr (Nat.factorial_pos k)
  field_simp

theorem account_next (m k : ℕ) (t : ℝ) :
    account m t (k+1) = account m t k + term m t (m+k+1) := by
  rw [account,sum_range_succ,account,fee,penalty,term,
    ←Nat.add_assoc,show m+1+k=m+k+1 by omega]

#print axioms next_term
#print axioms account_next
end
end GapTwo.Chen
