module
public import FactorMoments
public import FermatBank

@[expose] public section


/-! A tunable error estimate for the same base-2 readings. The integer
comparison accepts the original exponent as well as larger ones. The
calculation of parameters can be external. The proof checks them. -/
namespace SingleBase.Tuned
open ShiftTransfer ShiftTest Finset SieveKit
noncomputable section

structure Ticket (N j a m u : ℕ) : Prop where
  room : 2^(a+3*a*m) ≤ N
  size : N ≤ 2^j
  price : 2^a*(j+1)^u ≤ (j+1)*(u+1)^(m+1)

variable {N j a m u : ℕ}

theorem legacy (room : 2^(a+3*a*a) ≤ N) (size : N ≤ 2^j) : Ticket N j a a 1 :=
  ⟨room,size,by rw [pow_one,mul_comm]; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right
      (by decide) (Nat.le_succ a))⟩

theorem cover {s : Screen} (test : usesTwo s) (size : N ≤ 2^j) (a m : ℕ) :
    errs s N ⊆ shortSet N (2^a) ∪ longSet N (2^a) j ∪
      (manyFactors N (m+1) ∪ Icc 1 (((2^a)^3)^m)) := by
  intro n hn
  obtain ⟨w,yes,bad⟩ := mem_filter.mp hn
  obtain ⟨l,h⟩ := mem_Ioc.mp w
  by_cases big : ∃ p ∈ n.primeFactors, (2^a)^3 ≤ p^n.factorization p
  · obtain ⟨p,pr,f⟩ := big
    exact mem_union_left _ (large_power size (by positivity) l h (test n l yes) bad pr f)
  apply mem_union_right
  by_cases many : m+1 ≤ n.primeFactors.card
  · exact mem_union_left _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,h⟩,many⟩)
  push Not at big
  apply mem_union_right
  apply mem_Icc.mpr
  refine ⟨by omega,?_⟩
  calc
    n = _ := Nat.prod_primeFactors_pow_factorization (by omega : n ≠ 0)
    _ ≤ ((2^a)^3)^n.primeFactors.card := prod_le_pow_card _ _ _ fun p hp => (big p hp).le
    _ ≤ _ := Nat.pow_le_pow_right (by positivity) (by omega)

theorem crowded (t : Ticket N j a m u) :
    2^a*(manyFactors N (m+1)).card ≤ (j+1)*N := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < (u+1)^(m+1) by positivity)
  calc
    _ = 2^a*((u+1)^(m+1)*(manyFactors N (m+1)).card) := by ac_rfl
    _ ≤ 2^a*((j+1)^u*N) := Nat.mul_le_mul_left _ (tail_cost u (m+1) t.size)
    _ ≤ _ := by
      rw [← mul_assoc]
      exact (Nat.mul_le_mul_right N t.price).trans_eq (by ac_rfl)

theorem bound {s : Screen} (test : usesTwo s) (t : Ticket N j a m u) :
    2^a*(errs s N).card ≤ (2*j+4)*N := by
  have cap : 2^a*(Icc 1 (((2^a)^3)^m)).card ≤ N := by
    rw [Nat.card_Icc,Nat.add_sub_cancel,← pow_mul,← pow_mul,← pow_add]
    convert t.room using 2
    ring
  have cnt := (card_le_card (cover test t.size a m)).trans
    ((card_union_le ..).trans (Nat.add_le_add (card_union_le ..) (card_union_le ..)))
  have p := Nat.mul_le_mul_left (2^a) cnt
  simp only [mul_add] at p
  apply (p.trans (Nat.add_le_add (Nat.add_le_add (short_cost ..) (long_cost ..))
    (Nat.add_le_add (crowded t) cap))).trans
  exact le_of_eq (by ring)

theorem pair {s : Screen} (test : usesTwo s) {X : ℕ} (hx : 3 ≤ X)
    (t : Ticket (2*X+2) j a m u) :
    T X ≤ pairCount X s ∧ 2^a*(pairCount X s - T X) ≤ (4*j+8)*(2*X+2) := by
  obtain ⟨lo,hi⟩ := pair_bounds hx s
  refine ⟨lo,(Nat.mul_le_mul_left _ (Nat.sub_le_iff_le_add'.mpr hi)).trans ?_⟩
  rw [mul_left_comm]
  exact (Nat.mul_le_mul_left 2 (bound test t)).trans_eq (by ring)

def floor {X : ℕ} (hx : 3 ≤ X) (t : Ticket (2*X+2) j a m u)
    (more : List Screen) : SieveKit.Floor X where
  value := Bank.tally X more - ((4*j+8)*(2*X+2))/2^a
  valid := by
    apply Nat.sub_le_iff_le_add.mpr
    rw [add_comm]
    apply Nat.sub_le_iff_le_add.mp
    rw [Nat.le_div_iff_mul_le (by positivity),mul_comm]
    exact (pair (Bank.enforced more) hx t).2

theorem improves {X a' : ℕ} (hx : 3 ≤ X)
    (t : Ticket (2*X+2) j a m u) (base : Ticket (2*X+2) j a' a' 1)
    (better : a' ≤ a) (more : List Screen) :
    (floor hx base more).value ≤ (floor hx t more).value :=
  Nat.sub_le_sub_left (Nat.div_le_div_left
    (Nat.pow_le_pow_right (by decide) better) (Nat.two_pow_pos a')) _

#print axioms pair
#print axioms improves
end
end SingleBase.Tuned
