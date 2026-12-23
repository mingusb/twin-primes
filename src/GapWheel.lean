import GapScore

/-! Once every one of the 34 selected positions avoids 2 through 13,
every unselected position up to distance 156 has a small divisor.
This keeps the finite experiment distinct from the large-x argument. -/
namespace PrimeWindows.Gap
open Finset Classical
noncomputable section

def smallPrimes : Finset ℕ := {2,3,5,7,11,13}
def preSift (n : ℕ) : Prop :=
  ∀ p ∈ smallPrimes, ∀ h ∈ h34, (n+h)%p ≠ 0

set_option maxHeartbeats 5000000 in
theorem residues :
    ∀ p ∈ smallPrimes, ∀ r ∈ range p,
      (∀ h ∈ h34, (r+h)%p ≠ 0) → r = 10457%p := by
  decide +kernel

set_option maxHeartbeats 5000000 in
theorem local_table :
    ∀ i ∈ range 157, (∀ p ∈ smallPrimes, (10457+i)%p ≠ 0) ↔ i ∈ h34 := by
  decide +kernel

theorem shifted {n p : ℕ} (h : preSift n) (hp : p ∈ smallPrimes) :
    n%p = 10457%p := by
  have a : 0 < p := by
    simp [smallPrimes] at hp
    omega
  apply residues p hp _ (mem_range.mpr (Nat.mod_lt n a))
  intro j hj
  have q := h p hp j hj
  simpa only [Nat.mod_add_mod] using q

theorem open_slots {n i : ℕ} (h : preSift n) (hi : i ≤ 156) :
    (∀ p ∈ smallPrimes, (n+i)%p ≠ 0) ↔ i ∈ h34 := by
  rw [← local_table i (mem_range.mpr (by omega))]
  have a : ∀ p ∈ smallPrimes, (n+i)%p = (10457+i)%p := by
    intro p hp
    rw [Nat.add_mod,shifted h hp,← Nat.add_mod]
  constructor
  · exact fun g p hp => (a p hp) ▸ g p hp
  · exact fun g p hp => (a p hp).symm ▸ g p hp

theorem only_slots {n i : ℕ} (h : preSift n) (large : 13 < n)
    (hi : i ≤ 156) (prime : (n+i).Prime) : i ∈ h34 := by
  apply (open_slots h hi).mp
  intro p hp z
  have d := prime.eq_one_or_self_of_dvd p (Nat.dvd_of_mod_eq_zero z)
  simp [smallPrimes] at hp
  omega

theorem all_hits {n : ℕ} (h : preSift n) (large : 13 < n) :
    ((range 157).filter fun i => (n+i).Prime) = positions n := by
  ext i
  simp only [positions,mem_filter,mem_range]
  exact ⟨fun a => ⟨only_slots h large (by omega) a.2,a.2⟩,
    fun a => ⟨Nat.lt_succ_of_le (data34.2.2.2.1 i a.1),a.2⟩⟩

#print axioms residues
#print axioms local_table
#print axioms all_hits
end
end PrimeWindows.Gap
