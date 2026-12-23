module
public import PartnerTransfer

@[expose] public section


/-! The split point depends on the factor ratio. Keep k fixed prime
bases. Put x+2 ≤ D^(7k+7), with D=2^j. The first factor is at most
D^(3k+3). Cutting the second factor at D^(4k+4) balances the two costs. -/
namespace PrimeWindows.Benchmark
open Finset FactorRange ShiftTest.Facts ShiftTest.Facts.Fixed Classical
noncomputable section

private theorem four_j (j : ℕ) : 4*j ≤ (2^j)^2 := by
  induction j with
  | zero => decide
  | succ j ih =>
    rcases j with _ | j
    · decide
    rw [pow_succ _ (j+1),mul_pow]
    omega

theorem power34 {k j x : ℕ} (hk : 0 < k) {A : Basis k} {bs : List ℕ}
    (listed : tests A bs) (cap : x+2 ≤ (2^j)^(7*(k+1))) :
    4*j*(mistakes34 x bs).card ≤ totalCost A * (2^j)^(3*k+7) := by
  let D := 2^j
  have h : 0 < D := by unfold D; positivity
  let M := D^(3*(k+1))
  have size : (x+2)^3 ≤ M^7 := by
    apply (Nat.pow_le_pow_left cap 3).trans_eq
    change (D^(7*(k+1)))^3 = (D^(3*(k+1)))^7
    rw [← pow_mul D, ← pow_mul D,show 7*(k+1)*3 = 3*(k+1)*7 by omega]
  have first : 4*j*(2^(4*j))^2 ≤ D^(3*k+7) := by
    rw [mul_comm 4 j, pow_mul 2 j 4, ←pow_mul (2^j) 4 2]
    apply (Nat.mul_le_mul_right _ (show j*4 ≤ D^2 by
      rw [mul_comm]; exact four_j j)).trans
    change D^2 * D^(4*2) ≤ _
    rw [← pow_add]
    exact Nat.pow_le_pow_right h (by omega)
  have middle : 4*j*(box A (4*j) M (D^4)).card ≤ boxCost A * D^(3*k+7) := by
    apply (box_card A (4*j) M (D^4)).trans_eq
    rw [mul_assoc]
    unfold M
    rw [←pow_add,show 4+3*(k+1) = 3*k+7 by omega]
  have last : 4*j*(far A (4*j) (x+2) (D^4)).card ≤ 4*boxCost A * D^(3*k+7) := by
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < (D^4)^k)
    have e := far_bound A hk (4*j) (x+2) (j*4)
    rw [pow_mul] at e
    apply e.trans
    apply (Nat.mul_le_mul_left _ cap).trans_eq
    change 4 * boxCost A * D^(7*(k+1)) = _
    rw [← pow_mul D,show 7*(k+1) = 4*k+(3*k+7) by omega,pow_add]
    ring
  apply (Nat.mul_le_mul_left (4*j) (separate A listed (4*j) (D^4) size)).trans
  rw [mul_add,mul_add]
  apply (Nat.add_le_add (Nat.add_le_add first middle) last).trans_eq
  change _ = totalCost A * D^(3*k+7)
  unfold totalCost
  ring

theorem twoBases {j x : ℕ} {bs : List ℕ} (two : 2 ∈ bs) (three : 3 ∈ bs)
    (cap : x+2 ≤ (2^j)^21) :
    4*j*(mistakes34 x bs).card ≤ 26*(2^j)^13 := by
  have included : tests pair bs := by
    intro i
    change (if i = 0 then 2 else 3) ∈ bs
    split <;> assumption
  exact power34 (by decide) included cap

#print axioms power34
#print axioms twoBases
end
end PrimeWindows.Benchmark
