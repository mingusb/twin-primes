module
public import StartRows

@[expose] public section


namespace PrimeWindows.Gap.Frequency
open Finset Classical Filter Bare Guard Flanks Progression Extract RootBasis
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 9000

open Localize Erase Form
variable {H R : Finset ℕ} {x p : ℕ} {φ : Test} {L K : ℝ} {F : ℕ → ℕ → Site H}


open TrialBounds Recompute FiniteRows Renewal Buchstab Knots
variable {D : ∀ t, Data H t}

open OneProgression






end
end PrimeWindows.Gap.Frequency
