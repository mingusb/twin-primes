module
public import PeriodicTrap
public import ScaleUpper
public import OneCharge

@[expose] public section


/-! At arbitrarily large scales, every safe screen with the given
period accepts more than R false neighbours per true twin (in counts).
It may change between scales. A twin-free interval needs no exception. -/
namespace PeriodicTrap
open Finset SieveKit ShiftTest ShiftTest.Facts ShiftTransfer Classical
noncomputable section






end
end PeriodicTrap
