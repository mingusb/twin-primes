module
public import FixedBasis

@[expose] public section


/-! An explicit elementary small-order estimate. It is enough to count
prime divisors of differences, never to factor those differences. -/
namespace ShiftTest.Facts.Fixed
open Finset
noncomputable section

def largeFactors (L n : ℕ) := n.primeFactors.filter fun p => 2^L ≤ p

theorem bounded_factors {n L B : ℕ} (size : n ≤ 2^B) :
    L*(largeFactors L n).card ≤ B := by
  by_cases e : n = 0
  · simp [e,largeFactors]
  have dvd : (∏ p ∈ largeFactors L n, p) ∣ n :=
    (prod_dvd_prod_of_subset _ _ _ (filter_subset _ _)).trans (Nat.prod_primeFactors_dvd n)
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  rw [pow_mul]
  exact (pow_card_le_prod (largeFactors L n) id (2^L)
    (fun _ h => (mem_filter.mp h).2)).trans ((Nat.le_of_dvd (Nat.pos_of_ne_zero e) dvd).trans size)

def delta (a b : ℕ) := a-b + (b-a)

theorem delta_mem {r a b L : ℕ} (hr : r.Prime) (large : 2^L ≤ r)
    (ne : a ≠ b) (eq : a ≡ b [MOD r]) : r ∈ largeFactors L (delta a b) := by
  refine mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hr,?_,by unfold delta;omega⟩,large⟩
  unfold delta
  rcases le_total a b with h|h
  · rw [Nat.sub_eq_zero_of_le h,zero_add]
    exact (Nat.modEq_iff_dvd' h).mp eq
  rw [Nat.sub_eq_zero_of_le h,add_zero]
  exact (Nat.modEq_iff_dvd' h).mp eq.symm

variable {k : ℕ} (A : Basis k)

def sieve (L R : ℕ) := (Nat.primesLE R).filter fun r => 2^L ≤ r ∧ 0 < period A r

theorem sieve_card (L R : ℕ) : L*(sieve A L R).card ≤ 2*R := by
  have dvd : (∏ p ∈ sieve A L R, p) ∣ primorial R :=
    prod_dvd_prod_of_subset _ _ _ (filter_subset _ _)
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  rw [pow_mul,pow_mul]
  exact (pow_card_le_prod (sieve A L R) id (2^L) fun _ h => (mem_filter.mp h).2.1).trans
    ((Nat.le_of_dvd (primorial_pos R) dvd).trans (primorial_le_four_pow R))


#print axioms sieve_card
end
end ShiftTest.Facts.Fixed
