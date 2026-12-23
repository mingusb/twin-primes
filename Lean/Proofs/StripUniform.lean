module
public import StartTapered
public import StartUniform

@[expose] public section


namespace PrimeWindows.Gap.Frequency
open Finset Classical Filter Bare Guard Flanks Progression Extract RootBasis
noncomputable section
set_option maxHeartbeats 175000
set_option maxRecDepth 9000

open Localize Erase Form
variable {H R : Finset ℕ} {x p : ℕ} {φ : Test} {L K : ℝ} {F : ℕ → ℕ → Site H}


open Real
variable {i j : ℕ} {z u v δ : ℝ} {P : Finset ℕ}

open TrialBounds
variable {d : Data H x} {D : ∀ t, Data H t} {β : ℝ}

def allowed (H : Finset ℕ) (t : ℕ) := shifts t.primesLE (choices H)

theorem available (a : Admissible H) (t : ℕ) : (allowed H t).Nonempty := by
  rw [← Finset.card_pos]
  exact (prod_pos fun _ i => choices_nn a (Nat.mem_primesLE.mp i).2).trans_le
    (independent_choices (fun _ i => (Nat.mem_primesLE.mp i).2)
      (A:=choices H) (fun _ _ => filter_subset _ _))

open Recompute FiniteRows Renewal Buchstab Knots



end
end PrimeWindows.Gap.Frequency
