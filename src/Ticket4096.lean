import PrimeTickets
namespace SingleBase.PrimeTickets
open Finset SieveKit ShiftTransfer ShiftTest ShiftTest.Facts
noncomputable section

/-- Keep the entire integer cost of the four sets until the last comparison. -/
theorem priceFour {N H a j m L M c d U : ℕ} {s : Screen}
    (test : usesTwo s) (size : N ≤ 2^j) (cut : 2^a ≤ H)
    (long : bill N a j ≤ L*N)
    (many : M*(manyFactors N (m+1)).card ≤ U*N) (pos : 0 < M)
    (fits : d * (M*((1+L)*N) + (H*(U*N)+M*(H*(H^3)^m))) ≤ M*(H*(c*N))) :
    d*(errs s N).card ≤ c*N := by
  have bound := (price N H a j).trans long
  have sh := short_cost N H
  apply Nat.le_of_mul_le_mul_left _ (show 0 < M*H from
    Nat.mul_pos pos ((Nat.two_pow_pos a).trans_le cut))
  rw [mul_left_comm (M*H) d,mul_assoc M H (c*N)]
  apply le_trans _ fits
  apply Nat.mul_le_mul_left
  apply (Nat.mul_le_mul_left _ (union test size cut m)).trans
  rw [mul_add,mul_add (M*H) (manyFactors _ _).card, mul_assoc M H, mul_add H,
    one_add_mul (L:ℕ),mul_comm M H,mul_assoc H M,mul_comm H M,mul_assoc M H]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.add_le_add sh bound))
    (Nat.add_le_add (Nat.mul_le_mul_left _ many) le_rfl)

set_option exponentiation.threshold 8192

theorem errors4096 {N : ℕ} {s : Screen} (size : N = 2^4096) (test : usesTwo s) :
    2^42 * (errs s N).card ≤ 223*N := by
  have long : bill N (2^5) 4096 ≤ 14*N := (groups N 5 7).trans_eq (by ring)
  apply priceFour (H:=49*2^33) test size.le (by decide) long (tail_cost 3 36 size.le)
    (by decide)
  rw [size]
  decide +kernel

theorem pairs4096 {X : ℕ} {s : Screen} (size : 2*X+2 = 2^4096) (hx : 3 ≤ X)
    (test : usesTwo s) (skip : Pom.skipsThree s) :
    2^42 * (pairCount X s - T X) ≤ 223*(2*X+2) :=
  (Nat.mul_le_mul_left _ (Pom.unique_count hx s skip)).trans (errors4096 size test)

#print axioms priceFour
#print axioms pairs4096
end
end SingleBase.PrimeTickets
