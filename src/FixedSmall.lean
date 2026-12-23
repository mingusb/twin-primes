import FixedBasis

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
def small (L R D : ℕ) := (sieve A L R).filter fun r => period A r ≤ D^k
def expense := 3^k * (2*A.bits)

theorem sieve_card (L R : ℕ) : L*(sieve A L R).card ≤ 2*R := by
  have dvd : (∏ p ∈ sieve A L R, p) ∣ primorial R :=
    prod_dvd_prod_of_subset _ _ _ (filter_subset _ _)
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  rw [pow_mul,pow_mul]
  exact (pow_card_le_prod (sieve A L R) id (2^L) fun _ h => (mem_filter.mp h).2.1).trans
    ((Nat.le_of_dvd (primorial_pos R) dvd).trans (primorial_le_four_pow R))

theorem small_card {L R D : ℕ} (hk : 0 < k) (hl : 0 < L) (hd : 0 < D) :
    L * (small A L R D).card ≤ expense A * D^(k+1) := by
  let c : Fin k → ℕ := fun _ => D
  let pieces (x : Fin k → ℕ) := largeFactors L (delta (word A x) (word A c))
  have sub : small A L R D ⊆ (grid k (2*D)).biUnion pieces := by
    intro r h
    obtain ⟨u,v⟩ := mem_filter.mp h
    obtain ⟨a,large,pos⟩ := mem_filter.mp u
    have hr := (Nat.mem_primesLE.mp a).2
    obtain ⟨z,hz,ne,eq⟩ := centered A hk hr pos v
    exact mem_biUnion.mpr ⟨z,hz,delta_mem hr large ne eq⟩
  have lim : ∀ x ∈ grid k (2*D), (pieces x).card ≤ A.bits*(2*D)/L := by
    intro x hx
    rw [Nat.le_div_iff_mul_le hl,mul_comm]
    apply bounded_factors
    have b := word_size A hx
    have g := word_size A (show c ∈ grid k (2*D) from grid_mem.mpr fun _ => by unfold c; omega)
    unfold delta
    omega
  have cnt := (card_le_card sub).trans (card_biUnion_le_card_mul _ _ _ lim)
  rw [grid_size] at cnt
  calc
    _ ≤ L*((2*D+1)^k * (A.bits*(2*D)/L)) := Nat.mul_le_mul_left L cnt
    _ ≤ (2*D+1)^k * (A.bits*(2*D)) := by
      rw [mul_left_comm]
      exact Nat.mul_le_mul_left _ (Nat.mul_div_le _ _)
    _ ≤ (3*D)^k * (A.bits*(2*D)) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)
    _ = _ := by unfold expense; rw [mul_pow,pow_succ]; ring

#print axioms sieve_card
#print axioms small_card
end
end ShiftTest.Facts.Fixed
