import ClumpPack

namespace GapTwo.Clump
open Strip Strip.Survivor Finset Filter Real Classical
open ArithmeticFunction hiding log
open scoped Topology
open Strip.Survivor.Ordinary
open Strip.Triple (Y yp yl y_top)
open Wu2004MeanValue MathlibNt.SieveTheory.LinearSieve
open GapTwo.Screen
noncomputable section

variable {B n N : ℕ}

theorem budget (v j : ℕ) (h : n ≤ N) : coeff v j n ≤ word 1 v N ^ j := by
  induction j generalizing n with
  | zero => simp [coeff]
  | succ j ih =>
    rw [coeff,to_sum,pow_succ']
    refine (sum_le_sum (g:=fun i => tick (v+i) * word 1 v N ^ j) (fun i _ =>
      Nat.mul_le_mul_left _ (ih (by omega : n-i ≤ N)))).trans ?_
    rw [←sum_mul]
    apply Nat.mul_le_mul_right
    simp only [word,to_sum,one_pow,one_mul]
    exact sum_le_sum_of_subset_of_nonneg (range_mono h) (fun _ _ _ => Nat.zero_le _)

theorem no_carry (v j : ℕ) (b : 1 ≤ B) (p : 0 < n) :
    digit B v j n ≤ B^(n-1) * coeff v j n := by
  induction j generalizing n with
  | zero =>
    rw [digit,coeff,mul_one]
    exact one_le_pow₀ b
  | succ j ih =>
    rw [digit,coeff,to_sum,Finset.mul_sum]
    apply sum_le_sum
    intro i t
    have w := mem_range.mp t
    refine (Nat.mul_le_mul_left _ (ih (show 0 < n-i by omega))).trans_eq ?_
    conv => rhs; rw [show n-1 = i+(n-i-1) by omega,pow_add]
    ring

def unpack (B v j n : ℕ) := word B v n ^ j % (B^n) % (B-1)

theorem decode (v j : ℕ) (p : 0 < n) (h : word 1 v n ^ j < B-1) :
    coeff v j n = unpack B v j n := by
  have b : 1 ≤ B := by omega
  have c := (budget v j (le_refl n)).trans_lt h
  have k : digit B v j n < B^n := by
    refine (no_carry v j b p).trans_lt ?_
    conv => rhs; rw [←Nat.sub_add_cancel p,pow_succ]
    exact Nat.mul_lt_mul_of_pos_left (c.trans_le (Nat.sub_le _ _)) (pow_pos b _)
  have l : word B v n ^ j % B^n = digit B v j n % B^n :=
    word_power B v n j (le_refl n)
  have t : digit B v j n % (B-1) = coeff v j n % (B-1) := digit_mod v j n b
  rw [unpack,l,Nat.mod_eq_of_lt k,t,Nat.mod_eq_of_lt c]

#print axioms budget
#print axioms no_carry
#print axioms decode
end
end GapTwo.Clump
