module
public import ProductLimit
public import Mathlib.Data.Nat.Choose.Factorization
public import Mathlib.Data.Nat.Choose.Bounds

@[expose] public section


/-! Explicit growth of the product dictionary. Only the elementary
factorization of a central binomial coefficient is needed for the number
of primes. No prime number theorem or unproved density input enters. -/
namespace ShiftTest.Facts.Products
open Finset
noncomputable section

def smallPrimes (b : ℕ) := (range (b+1)).filter Nat.Prime

theorem many_primes {j : ℕ} (hj : 0 < j) :
    2^j ≤ 2*j*(smallPrimes (2^j)).card := by
  let n := 2^(j-1)
  have v : 2*n = 2^j := by
    rw [show 2*n = 2^(j-1)*2 by ring, ← pow_succ, Nat.sub_add_cancel hj]
  have low : 2^n ≤ (2*n).choose n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show 2 * (n+1)=2*n+1+1 by ring, Nat.choose_succ_succ, pow_succ]
      have left := Nat.choose_le_choose n (show 2*n ≤ 2*n+1 by omega)
      have right : (2*n).choose n ≤ (2*n+1).choose (n+1) := by
        rw [Nat.choose_succ_succ]
        omega
      rw [mul_two]
      exact Nat.add_le_add (ih.trans left) (ih.trans right)
  have pos : 0 < 2*n := by rw [v]; positivity
  have upper : (2*n).choose n ≤ (2*n)^(smallPrimes (2*n)).card := by
    let f (p : ℕ) := p ^ ((2*n).choose n).factorization p
    have e : (smallPrimes (2*n)).prod f = (2*n).choose n := by
      unfold smallPrimes
      rw [prod_filter_of_ne]
      · exact Nat.prod_pow_factorization_choose _ _ (by omega)
      intro p _ h
      by_contra u
      exact h (by simp [Nat.factorization_eq_zero_of_not_prime _ u])
    exact e.symm.le.trans (prod_le_pow_card _ _ _ fun _ _ => Nat.pow_factorization_choose_le pos)
  have h := low.trans upper
  rw [v,← pow_mul] at h
  have step := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h
  exact v.symm.le.trans (by rw [mul_assoc]; exact Nat.mul_le_mul_left 2 step)


theorem choose_many {n t M : ℕ} (pos : 0 < M) (size : 2*M*t ≤ n) :
    M^t ≤ n.choose t := by
  have u : t ≤ M*t := Nat.le_mul_of_pos_left _ pos
  rw [mul_assoc] at size
  apply Nat.le_of_mul_le_mul_left _ (Nat.factorial_pos t)
  rw [← Nat.descFactorial_eq_factorial_mul_choose]
  calc
    _ ≤ t^t * M^t := Nat.mul_le_mul_right _ (Nat.factorial_le_pow t)
    _ = (M*t)^t := by rw [mul_comm, mul_pow]
    _ ≤ (n+1-t)^t := Nat.pow_le_pow_left (by omega) _
    _ ≤ _ := Nat.pow_sub_le_descFactorial _ _


#print axioms many_primes
end
end ShiftTest.Facts.Products
