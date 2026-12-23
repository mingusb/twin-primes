module
public import ProductGrowth

@[expose] public section


/-! The size and efficiency of a menu can be traded off. The parameter
a controls the power of the logarithm in the number of bases. -/
namespace ShiftTransfer.Menu
open Finset ShiftTest.Facts ShiftTest.Facts.Products
noncomputable section

def blockBits (j a : ℕ) := Nat.log 2 (8*a*j)/(a-1)+1
def cutoff (j a : ℕ) := 2^(a*blockBits j a)
def tests (j a : ℕ) := primeList (cutoff j a)
def length (j a : ℕ) := (j+2)/blockBits j a+1

lemma abundance {m a t : ℕ} (mp : 0 < m) (ap : 2 ≤ a)
    (space : 4*(a*m*t) ≤ 2^((a-1)*m)) :
    2^(m*t) ≤ (words (primeList (2^(a*m))) (2^(a*m*t))).card := by
  have p : 0 < a*m := by have : 0 < a := by omega
                         positivity
  have size : 2*2^m*t ≤ (smallPrimes (2^(a*m))).card := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (by decide : 0 < 2) p)
    calc
      _ = 4*(a*m*t)*2^m := by ring
      _ ≤ 2^((a-1)*m)*2^m := Nat.mul_le_mul_right _ space
      _ = 2^(a*m) := by
        rw [← pow_add,Nat.sub_mul,one_mul,Nat.sub_add_cancel
          (Nat.le_mul_of_pos_left _ (by omega : 0 < a))]
      _ ≤ _ := many_primes p
  rw [pow_mul]
  apply (choose_many (by positivity) size).trans
  apply choose_bound (b:=2^(a*m)) _ _ _ (by rw [← pow_mul])
  · exact fun _ h => (mem_filter.mp h).2
  · simp [smallPrimes,primeList]
  · intro x hx
    exact Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hx).1)

lemma room72 {n : ℕ} (h : 20 ≤ n) : 72*n*n < 2^n := by
  induction n, h using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [pow_succ]
    nlinarith

theorem balance {j a : ℕ} (hj : 64 ≤ j) (ha : 2 ≤ a) (le : a ≤ j) :
    2*blockBits j a + 4 ≤ j ∧ 8*a*j ≤ 2^((a-1)*blockBits j a) := by
  have ap : 0 < a-1 := by omega
  let n := j/2-4
  have hn : 20 ≤ n := by unfold n; omega
  have three : j ≤ 3*n := by unfold n; omega
  have aj : 8*a*j < 2^n := by
    calc
      _ ≤ 8*(3*n)*(3*n) := Nat.mul_le_mul (Nat.mul_le_mul_left 8 (le.trans three)) three
      _ = 72*n*n := by ring
      _ < _ := room72 hn
  have pos : 0 < 8*a*j := by have : 0 < a := by omega
                             have : 0 < j := by omega
                             positivity
  have u := (Nat.log_lt_iff_lt_pow (by decide : 1 < 2) pos.ne').mpr aj
  have v := Nat.div_le_self (Nat.log 2 (8*a*j)) (a-1)
  constructor
  · unfold blockBits; unfold n at u; omega
  apply (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (8*a*j)).le.trans
  apply Nat.pow_le_pow_right (by decide)
  rw [mul_comm (a-1) (blockBits j a)]
  exact (Nat.div_lt_iff_lt_mul ap).mp (Nat.lt_succ_self (Nat.log 2 (8*a*j)/(a-1)))

theorem control {j a : ℕ} (hj : 64 ≤ j) (ha : 2 ≤ a) (le : a ≤ j) :
    2^(j+3) ≤ (words (tests j a) (2^(a*blockBits j a*length j a))).card ∧
      2*(a*blockBits j a*length j a) ≤ 3*a*j := by
  let m := blockBits j a
  let t := length j a
  obtain ⟨short,high⟩ := balance hj ha le
  have mp : 0 < m := Nat.succ_pos _
  have width : j+3 ≤ m*t := by
    rw [mul_comm]
    exact (Nat.div_lt_iff_lt_mul mp).mp (Nat.lt_succ_self _)
  have span : 2*(m*t) ≤ 3*j := by
    change 2*(m*((j+2)/m+1)) ≤ 3*j
    rw [mul_add,mul_one]
    have v := Nat.mul_div_le (j+2) m
    change 2*m +4 ≤ j at short
    omega
  have w : 2*(a*m*t) ≤ 3*a*j := by
    linarith only [Nat.mul_le_mul_left a span]
  refine ⟨(Nat.pow_le_pow_right (by decide) width).trans
    (abundance mp ha ?_),w⟩
  exact le_trans (by linarith only [w,Nat.zero_le (a*j)] : 4*(a*m*t) ≤ 8*a*j) high


#print axioms control
end
end ShiftTransfer.Menu
