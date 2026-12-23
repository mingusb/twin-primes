module
public import OrderBudget

@[expose] public section


/-! An explicit version of a classical negligible-error principle.
Our elementary bound is weaker than the asymptotic one in Erdős,
On pseudoprimes and Carmichael numbers, (5), (7)–(10). It is uniform
over all secondary screens that keep primes and enforce base 2. -/
namespace SingleBase
open ShiftTransfer ShiftTest ShiftTest.Facts Finset SieveKit SieveFusion
noncomputable section

def usesTwo (s : Screen) : Prop :=
  ∀ n : ℕ, 3 < n → s.keep n = true → baseTwo n

theorem just_two : usesTwo (fermat 2) := by
  intro n hn ok
  rcases (same_test ..).mp ok with h|h
  · exact False.elim ((Nat.not_dvd_of_pos_of_lt (by decide) (by omega : 2 < n)) h)
  exact h

theorem cover {s : Screen} (test : usesTwo s) {N a j : ℕ} (size : N ≤ 2^j) :
    errs s N ⊆ shortSet N (2^a) ∪ longSet N (2^a) j ∪
      (crowded N (2^a) ∪ Icc 1 (((2^a)^3)^a)) := by
  intro n hn
  obtain ⟨w,yes,bad⟩ := mem_filter.mp hn
  obtain ⟨l,h⟩ := mem_Ioc.mp w
  by_cases big : ∃ p ∈ n.primeFactors, (2^a)^3 ≤ p^n.factorization p
  · obtain ⟨p,pr,f⟩ := big
    exact mem_union_left _ (large_power size (by positivity) l h (test n l yes) bad pr f)
  apply mem_union_right
  by_cases many : a ≤ n.primeFactors.card
  · exact mem_union_left _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,h⟩,
      (Nat.pow_le_pow_right (by decide) many).trans (rich (by omega))⟩)
  push Not at big
  apply mem_union_right
  apply mem_Icc.mpr
  refine ⟨by omega,?_⟩
  calc
    n = _ := Nat.prod_primeFactors_pow_factorization (by omega : n ≠ 0)
    _ ≤ ((2^a)^3)^n.primeFactors.card := prod_le_pow_card _ _ _ fun p hp => (big p hp).le
    _ ≤ _ := Nat.pow_le_pow_right (by positivity) (by omega)

/-- For use with a single test as well as any prime-safe refinement. -/
theorem bound {s : Screen} (test : usesTwo s) {N a j : ℕ}
    (room : 2^(a+3*a*a) ≤ N) (size : N ≤ 2^j) :
    2^a * (errs s N).card ≤ (2*j+4)*N := by
  have cap : 2^a*(Icc 1 (((2^a)^3)^a)).card ≤ N := by
    rw [Nat.card_Icc,Nat.add_sub_cancel,← pow_mul,← pow_mul,← pow_add]
    convert room using 2
    ring
  have cnt := (card_le_card (cover (a:=a) test size)).trans
    ((card_union_le ..).trans (Nat.add_le_add (card_union_le ..) (card_union_le ..)))
  have u := Nat.mul_le_mul_left (2^a) cnt
  simp only [mul_add] at u
  apply (u.trans (Nat.add_le_add (Nat.add_le_add (short_cost ..) (long_cost ..))
    (Nat.add_le_add (crowded_cost size) cap))).trans
  exact le_of_eq (by ring)

theorem pair {s : Screen} (test : usesTwo s) {X a j : ℕ} (hx : 3 ≤ X)
    (room : 2^(a+3*a*a) ≤ 2*X+2) (size : 2*X+2 ≤ 2^j) :
    T X ≤ pairCount X s ∧ 2^a*(pairCount X s - T X) ≤ (4*j+8)*(2*X+2) := by
  obtain ⟨lo,hi⟩ := pair_bounds hx s
  refine ⟨lo,(Nat.mul_le_mul_left _ (Nat.sub_le_iff_le_add'.mpr hi)).trans ?_⟩
  rw [mul_left_comm]
  exact (Nat.mul_le_mul_left 2 (bound test room size)).trans_eq (by ring)

#print axioms bound
#print axioms pair
end
end SingleBase
