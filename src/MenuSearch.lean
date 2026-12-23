import SquareRootMenu
import Mathlib.Data.Nat.Choose.Sum

/-! A small certificate for a search over test lists. The arithmetic
in the last hypothesis is all that a proposed error must satisfy.
A search engine may pick the parameters but cannot validate itself. -/
namespace ShiftTransfer.Menu
open ShiftTest ShiftTest.Facts Products SieveKit Finset
noncomputable section

theorem binomial {X u L d t C M e : ℕ} (hx : 3 ≤ X) (hu : 3 ≤ u)
    (size : 2*X+2 < (u+1)^3) (scale : (2^L)^2 ≤ X)
    (ms : 2*X+2 < (M+1)^2)
    (layers : C ≤ (smallPrimes (2^d)).card.choose t)
    (fits : C*(d*t)*M < L*(C-M)*(e+1)) :
    pairCount X (cheap u (primeList (2^d))) ≤ T X + e := by
  have enough : C ≤ (words (primeList (2^d)) (2^(d*t))).card := by
    apply layers.trans
    apply choose_bound (b:=2^d) _ _ _ (by rw [← pow_mul])
    · exact fun _ h => (mem_filter.mp h).2
    · simp [smallPrimes,primeList]
    · exact fun _ h => Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp h).1)
  have pos : 0 < C := Nat.pos_of_ne_zero (by intro z; rw [z] at fits; simp at fits)
  have cap : (2*X+2).sqrt ≤ M := by
    apply Nat.le_of_lt_succ
    rw [Nat.sqrt_lt]
    simpa only [sq] using ms
  have h := general hx hu size scale pos enough
  apply Nat.sub_le_iff_le_add'.mp
  by_contra! big
  exact fits.not_ge ((Nat.mul_le_mul (Nat.mul_le_mul_left L (Nat.sub_le_sub_left cap C))
    big).trans (h.trans (Nat.mul_le_mul_left _ cap)))

theorem from_bases {X u L d t n C M e : ℕ} (hx : 3 ≤ X) (hu : 3 ≤ u)
    (size : 2*X+2 < (u+1)^3) (scale : (2^L)^2 ≤ X)
    (ms : 2*X+2 < (M+1)^2) (supply : n ≤ (smallPrimes (2^d)).card)
    (choose : t.factorial*C ≤ n.descFactorial t)
    (fits : C*(d*t)*M < L*(C-M)*(e+1)) :
    pairCount X (cheap u (primeList (2^d))) ≤ T X + e := by
  apply binomial hx hu size scale ms _ fits
  rw [Nat.descFactorial_eq_factorial_mul_choose] at choose
  exact (Nat.le_of_mul_le_mul_left choose (Nat.factorial_pos t)).trans (Nat.choose_le_choose _ supply)

theorem from_supply {d n : ℕ} (hd : 0 < d) (s : 2*d*n ≤ 2^d) :
    n ≤ (smallPrimes (2^d)).card :=
  Nat.le_of_mul_le_mul_left (s.trans (many_primes hd)) (by positivity)

/-- Counting the entire binomial row improves the certified supply
of primes. This uses the elementary Chebyshev argument and the
factorization lemmas of Mathlib. -/
theorem row_supply {d k : ℕ} (hd : 0 < d) (ok : d*k ≤ 2^d-2) :
    k ≤ (smallPrimes (2^d)).card := by
  let n := 2^d
  let m := n/2
  have pos : 0 < n := by unfold n; positivity
  have span : 2^n ≤ (n+1)*n.choose m := by
    rw [← Nat.sum_range_choose]
    simpa only [card_range,smul_eq_mul] using sum_le_card_nsmul (range (n+1))
      (n.choose) (n.choose m) (fun i _ => Nat.choose_le_middle i n)
  have bound : n.choose m ≤ n^(smallPrimes n).card := by
    let f (p : ℕ) := p ^ (n.choose m).factorization p
    have eq : (smallPrimes n).prod f = n.choose m := by
      unfold smallPrimes
      rw [prod_filter_of_ne]
      · exact Nat.prod_pow_factorization_choose _ _ (Nat.div_le_self ..)
      intro p _ h
      by_contra u
      exact h (by simp [Nat.factorization_eq_zero_of_not_prime _ u])
    exact eq.symm.le.trans (prod_le_pow_card _ _ _ fun _ _ => Nat.pow_factorization_choose_le pos)
  have h := span.trans (Nat.mul_le_mul (show n+1 ≤ 2^(d+1) by
    rw [pow_succ]; change n+1 ≤ n*2; omega) bound)
  change 2^n ≤ 2^(d+1)*(2^d)^(smallPrimes n).card at h
  rw [← pow_mul,← pow_add] at h
  have e := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h
  by_contra! bad
  have v := Nat.mul_le_mul_left d (show (smallPrimes n).card+1 ≤ k from bad)
  rw [mul_add,mul_one] at v
  change d*k ≤ n-2 at ok
  have q : 2 ≤ n := Nat.pow_le_pow_right (by decide : 0 < 2) hd
  omega

theorem old_display {X u L e : ℕ} (big : 128^6 ≤ 2*X+2) (size : 2*X+2 < (u+1)^3)
    (scale : (2^L)^2 ≤ X) (fits : 14^3*(2*X+2)^2 < (L*(e+1))^3) :
    count X u ≤ T X + e := by
  apply Nat.sub_le_iff_le_add'.mp
  by_contra! v
  exact fits.not_ge ((Nat.pow_le_pow_left (Nat.mul_le_mul_left L v) _).trans (tight big size scale))

#print axioms from_bases
end
end ShiftTransfer.Menu
