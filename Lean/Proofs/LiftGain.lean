module
public import LiftKernel

@[expose] public section


namespace GapTwo.Lift
open Strip Finset Filter Real Classical
noncomputable section

theorem step (m : ℕ) : (2:ℝ)^m ≤ 2^(m+1)-1 := by
  rw [pow_succ]
  linarith only [one_le_pow₀ (by norm_num : (1:ℝ)≤2) (n:=m)]

theorem gain_ge (m : ℕ) : 1 ≤ gain m := by
  induction m with
  | zero => simp [gain]
  | succ m ih =>
    rw [gain]
    exact one_le_mul_of_one_le_of_one_le
      ((one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)).trans (step m)) ih

theorem gain_mono : Monotone gain := by
  refine monotone_nat_of_le_succ fun m => ?_
  rw [gain]
  exact le_mul_of_one_le_left (zero_le_one.trans (gain_ge m))
    ((one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)).trans (step m))

theorem quadratic (d : ℕ) : (2:ℝ)^(d*(2*d+1)) ≤ gain (2*d+1) := by
  induction d with
  | zero => norm_num [gain]
  | succ d ih =>
    let i := 2*d+1
    have q : (d+1)*(2*(d+1)+1) = (i+1)+(i+d*(2*d+1)) := by unfold i;ring
    rw [q,pow_add,pow_add 2 i (d*(2*d+1)),show 2*(d+1)+1 = i+1+1 by unfold i;omega,
      gain,gain]
    exact mul_le_mul (step (i+1))
      (mul_le_mul (step i) ih (by positivity) ((by positivity : (0:ℝ) ≤ 2^i).trans (step i)))
      (by positivity) ((by positivity : (0:ℝ) ≤ 2^(i+1)).trans (step (i+1)))

/-- Number of pairs of extra cancellation steps, depending only on X. -/
def depth (X : ℕ) := (Nat.log 2 X / 2).sqrt + 1

theorem dominates (X : ℕ) : (X:ℝ) < gain (2*depth X+1) := by
  have q : Nat.log 2 X / 2 < depth X * depth X := Nat.lt_succ_sqrt _
  have u : Nat.log 2 X + 1 ≤ depth X * (2*depth X+1) := by
    rw [show depth X * (2*depth X+1) = 2*(depth X * depth X) + depth X by ring]
    omega
  have w := (Nat.lt_pow_succ_log_self (x:=X) (by decide : 1 < 2)).trans_le
    (Nat.pow_le_pow_right (by decide : 0 < 2) u)
  exact (show (X:ℝ) < (2:ℝ)^(depth X*(2*depth X+1)) by exact_mod_cast w).trans_le
    (quadratic _)

#print axioms gain_mono
#print axioms dominates
end
end GapTwo.Lift
