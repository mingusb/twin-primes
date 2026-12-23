module
public import GapScore

@[expose] public section


/-! Once every one of the 34 selected positions avoids 2 through 13,
every unselected position up to distance 156 has a small divisor.
This keeps the finite experiment distinct from the large-x argument. -/
namespace PrimeWindows.Gap
open Finset Classical
noncomputable section

def smallPrimes : Finset ℕ := {2,3,5,7,11,13}

set_option maxHeartbeats 5000000 in
theorem residues :
    ∀ p ∈ smallPrimes, ∀ r ∈ range p,
      (∀ h ∈ h34, (r+h)%p ≠ 0) → r = 10457%p := by
  decide +kernel

set_option maxHeartbeats 5000000 in
theorem local_table :
    ∀ i ∈ range 157, (∀ p ∈ smallPrimes, (10457+i)%p ≠ 0) ↔ i ∈ h34 := by
  decide +kernel





#print axioms residues
#print axioms local_table
end
end PrimeWindows.Gap
