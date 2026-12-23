import LiftRepresent

/-! All moments, including the size of the interval's prime population,
are observations of a single finite histogram. -/
namespace GapTwo.Lift
open Strip Finset Filter Real Classical
open ArithmeticFunction hiding log
open GapTwo.Moments
noncomputable section

def bins (X : ℕ) := insert 0 ((primes X).image degree)
def countAt (X j : ℕ) := ((primes X).filter (fun p => degree p = j)).card
def reading (s : Finset ℕ) (N : ℕ → ℕ) (t : ℝ) :=
    ∑ j ∈ s, (N j:ℝ) * t^j

theorem bin_zero (X : ℕ) : countAt X 0 = (Soft.twins X).card := by
  unfold countAt Soft.twins
  congr 1
  ext p
  have v := cardFactors_pos_iff_one_lt.mpr (show 1 < p+2 by omega)
  rw [mem_filter,mem_filter,degree,←cardFactors_eq_one_iff_prime]
  exact and_congr_right (fun _ => by omega)

theorem bin_reading (X : ℕ) (r : ℝ) :
    reading (bins X) (countAt X) r = Soft.mass r X := by
  have e : ∀ p ∈ primes X, degree p ∈ bins X :=
    fun _ hp => mem_insert_of_mem (mem_image_of_mem degree hp)
  have h := sum_fiberwise_of_maps_to' (g:=degree) e (fun j => r^j)
  simp only [sum_const,nsmul_eq_mul] at h
  exact h

theorem bin_count (X : ℕ) : ∑ j ∈ bins X, countAt X j = (primes X).card := by
  have p := bin_reading X 1
  simp [reading,Soft.mass,Tail.total] at p
  exact_mod_cast p

theorem bin_support {X j : ℕ} (v : 0 < countAt X j) : j ∈ bins X := by
  obtain ⟨p,a⟩ := card_pos.mp v
  obtain ⟨b,rfl⟩ := mem_filter.mp a
  exact mem_insert_of_mem (mem_image_of_mem degree b)

theorem three_bins (k X : ℕ) :
    (Pool.survivors k X).card ≤ ∑ j ∈ Icc k (k+2), countAt X j := by
  have v : ∀ p ∈ Pool.survivors k X, degree p ∈ Icc k (k+2) := by
    intro p hp
    obtain ⟨_,l,h⟩ := mem_filter.mp hp
    rw [degree,mem_Icc];omega
  have y := sum_fiberwise_of_maps_to' (g:=degree) v (fun _ => (1:ℕ))
  simp only [sum_const,nsmul_eq_mul,mul_one,Nat.cast_id] at y
  rw [←y]
  exact sum_le_sum (fun j _ => card_le_card (filter_subset_filter _ (filter_subset _ _)))

#print axioms bin_zero
#print axioms bin_reading
#print axioms bin_count
#print axioms three_bins
end
end GapTwo.Lift
