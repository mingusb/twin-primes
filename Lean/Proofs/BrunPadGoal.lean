module
public import BrunPadTotal
public import BrunRead

@[expose] public section


namespace PrimeWindows.Brun.Repair
open Finset PrimeWindows.checks Real Sample
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000

open Table19 Compensated
def upperMoments : Prop :=
  bothPrimes (10^18) ≤ bothPrimes (10^17) + first.mass ∧
  bothPrimes (10^19) ≤ bothPrimes (10^18) + second.mass






attribute [local irreducible] Sample.Four Compensated.pairs partialSum


end
end PrimeWindows.Brun.Repair
