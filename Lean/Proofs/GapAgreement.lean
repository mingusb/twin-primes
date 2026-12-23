module
public import GapBand

@[expose] public section


/-! Transfer arbitrary weighted observations of whole short windows,
including jointly evaluated endpoint and vacancy tests. One account
covers all tests, no factor for the number of tests in the bank. -/
namespace PrimeWindows.Gap
open Finset SieveKit ShiftTransfer Classical SingleBase
noncomputable section

def agrees (t : Screen) (n : ℕ) : Prop :=
  ∀ h : ℕ, h ≤ 156 → (t.keep (n+h) = true ↔ Nat.Prime (n+h))

def changed (s : Finset ℕ) (t : Screen) := s.filter fun n => ¬agrees t n



end
end PrimeWindows.Gap
