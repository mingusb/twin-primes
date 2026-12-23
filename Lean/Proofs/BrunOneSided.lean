module
public import BrunSample

@[expose] public section


namespace PrimeWindows.Brun.Sample
open Finset PrimeWindows.checks Real
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000

open Table19 Compensated
/-- Keep the compensation model but allow four layers. Two suffice
for a collection of buckets followed by a single total. -/
def Four : Prop := ∃ (xs : List ℝ) (k : ℕ) (y : ℝ),
    xs.Perm (pairs (10^17)) ∧ k ≤ 4 ∧ Layer k xs y ∧
    |y-1.8347006694414| ≤ 1/10^13











end
end PrimeWindows.Brun.Sample
