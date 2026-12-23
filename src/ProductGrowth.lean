import ProductLimit
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Choose.Bounds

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

theorem prime_supply {a m : ℕ} (a2 : 2 ≤ a) (m1 : 0 < m)
    (room : 4*(a*m) ≤ 2^m) :
    2 * 2^((a-1)*m) ≤ (smallPrimes (2^(a*m))).card := by
  have j : 0 < a*m := by positivity
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*(a*m) by positivity)
  calc
    _ = 4*(a*m) * 2^((a-1)*m) := by ring
    _ ≤ 2^m * 2^((a-1)*m) := Nat.mul_le_mul_right _ room
    _ = 2^(a*m) := by rw [← pow_add, Nat.sub_mul, one_mul,
      Nat.add_sub_of_le (Nat.le_mul_of_pos_left _ (by omega : 0 < a))]
    _ ≤ _ := many_primes j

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

theorem many_words {a m t X : ℕ} (a2 : 2 ≤ a) (m1 : 0 < m)
    (room : 4*(a*m) ≤ 2^m) (width : t ≤ 2^m)
    (xlo : 2^(2*a*m*t) ≤ X) :
    2^((a-2)*m*t) ≤ (words (primeList (2^(a*m))) X.sqrt).card := by
  let b := 2^(a*m)
  have small : b^t ≤ X.sqrt := by
    rw [Nat.le_sqrt,← sq]
    unfold b
    rw [← pow_mul,← pow_mul,show a*m*(t*2)=2*a*m*t by ring]
    exact xlo
  have size : 2*2^((a-2)*m)*t ≤ (smallPrimes b).card := by
    apply le_trans (Nat.mul_le_mul_left _ width)
    rw [mul_assoc,← pow_add,show (a-2)*m+m=(a-1)*m by
      rw [Nat.sub_mul, Nat.sub_mul, one_mul]
      have z := Nat.mul_le_mul_right m a2
      omega]
    exact prime_supply a2 m1 room
  rw [pow_mul]
  apply (choose_many (by positivity) size).trans
  apply choose_bound (b:=b) _ _ _ small
  · exact fun _ h => (mem_filter.mp h).2
  · simp [smallPrimes,primeList,b]
  · intro p hp
    exact Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hp).1)

#print axioms many_primes
#print axioms many_words
end
end ShiftTest.Facts.Products
