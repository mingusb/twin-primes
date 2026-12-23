import SmoothSupply
import FactorRange

/-! Reject an entire range of semiprimes using just the Fermat tests.
For p+2 = r*q with r^v ≤ q^u, use enough products to force at least
r distinct roots of a polynomial of degree at most r-1 modulo q. -/
namespace ShiftTest.Facts.Products
open Finset
noncomputable section

theorem multiply_bound {u v x Y J A B : ℕ} (lt : u < v)
    (scale : (16*J)^v ≤ Y^(v-u)) (big : Y ≤ x) (yp : 0 < Y)
    (growth : Y*A ≤ 8*J*B) (ih : (x/Y)^u ≤ A^v) :
    (x+1)^u ≤ B^v := by
  have size : x+1 ≤ 2*Y*(x/Y) := by
    have h := Nat.mod_lt x yp
    have n := Nat.mod_add_div x Y
    have w := Nat.mul_le_mul_left Y (show 1 ≤ x/Y from Nat.div_pos big yp)
    rw [mul_one] at w
    rw [mul_assoc]
    omega
  have charge : (2*Y)^u * (8*J)^v ≤ Y^v := by
    calc
      _ = (2^u*(8*J)^v)*Y^u := by rw [mul_pow]; ring
      _ ≤ (2^v*(8*J)^v)*Y^u := by
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) lt.le))
      _ ≤ Y^(v-u)*Y^u := by
        rw [← mul_pow,show 2*(8*J)=16*J by ring]
        exact Nat.mul_le_mul_right _ scale
      _ = _ := by rw [← pow_add,Nat.sub_add_cancel lt.le]
  apply Nat.le_of_mul_le_mul_right _ (pow_pos yp v)
  calc
    (x+1)^u * Y^v ≤ (2*Y*(x/Y))^u * Y^v := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left size _)
    _ = (2*Y)^u * ((x/Y)^u * Y^v) := by rw [mul_pow,mul_assoc]
    _ ≤ (2*Y)^u * (A^v * Y^v) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ ih)
    _ = (2*Y)^u * (Y*A)^v := by rw [mul_comm (A^v),← mul_pow]
    _ ≤ (2*Y)^u * (8*J*B)^v := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left growth _)
    _ = ((2*Y)^u * (8*J)^v) * B^v := by rw [mul_pow (8*J),mul_assoc]
    _ ≤ _ := (Nat.mul_le_mul_right _ charge).trans_eq (mul_comm ..)

theorem smooth {u v k J : ℕ} {bs : List ℕ} (lt : u < v)
    (hk : 6 ≤ k) (scale : (16*J)^v ≤ (2^(2*k))^(v-u))
    (full : Covers bs (2^(2*k))) (x : ℕ) (xp : 0 < x) (cap : x ≤ 2^J) :
    x^u ≤ (words bs x).card^v := by
  induction x using Nat.strong_induction_on with
  | ind x prev =>
    by_cases small : x ≤ 2^(2*k)
    · rw [all_words small full]
      exact Nat.pow_le_pow_right xp lt.le
    have yp : 1 < 2^(2*k) := one_lt_pow₀ (by decide) (by omega)
    have lo := Nat.div_pos (le_of_not_ge small) (show 0 < 2^(2*k) by positivity)
    have h := prev _ (Nat.div_lt_self xp yp) lo ((Nat.div_le_self ..).trans cap)
    exact (Nat.pow_le_pow_left (Nat.le_succ x) _).trans
      (multiply_bound lt scale (le_of_not_ge small) (by positivity) (step cap hk full) h)

/-- Necessary size of the common divisor for every prime divisor q.
There is no primality assumption on the cofactor r. -/
theorem obstruction {u v k J r q : ℕ} {bs : List ℕ} (lt : u < v)
    (hk : 6 ≤ k) (scale : (16*J)^v ≤ (2^(2*k))^(v-u))
    (full : Covers bs (2^(2*k))) (hr : 1 < r) (hq : q.Prime)
    (cap : q ≤ 2^J) (pa : passesList bs (r*q)) :
    q^u ≤ (Nat.gcd (r-1) (q-1))^v := by
  let : Fact q.Prime := ⟨hq⟩
  have qp := hq.one_lt
  have a := force_gcd_any hr hq (show q-1 < q by omega) pa
  by_cases small : q ≤ 2^(2*k)
  · have prod := products_pass hr hq pa hq.pos (by
      rw [hq.primeFactors, singleton_subset_iff,List.mem_toFinset]
      exact full q hq small)
    have z := lower_mod_factor hr hq prod
    rw [ZMod.natCast_self,zero_pow (by omega : r-1 ≠ 0)] at z
    exact False.elim (zero_ne_one z)
  have bound : q-1 ≤ 2^J := (Nat.sub_le _ _).trans cap
  have size : 2^(2*k) ≤ q-1 := by omega
  have d := smooth lt hk scale full _ (Nat.div_pos size (by positivity))
    ((Nat.div_le_self ..).trans bound)
  have c := multiply_bound lt scale size (by positivity) (step bound hk full) d
  rw [Nat.sub_add_cancel (by omega : 1 ≤ q)] at c
  exact c.trans (Nat.pow_le_pow_left a _)

theorem excludes {u v k J r q : ℕ} {bs : List ℕ} (lt : u < v)
    (hk : 6 ≤ k) (scale : (16*J)^v ≤ (2^(2*k))^(v-u))
    (full : Covers bs (2^(2*k))) (hr : 1 < r) (hq : q.Prime)
    (sep : r^v ≤ q^u) (cap : q ≤ 2^J) : ¬ passesList bs (r*q) := by
  intro pa
  have a := obstruction lt hk scale full hr hq cap pa
  have g := Nat.gcd_le_left (q-1) (show 0 < r-1 by omega)
  exact (sep.trans a).not_gt (Nat.pow_lt_pow_left (by omega) (by omega))

#print axioms smooth
#print axioms obstruction
#print axioms excludes
end
end ShiftTest.Facts.Products
