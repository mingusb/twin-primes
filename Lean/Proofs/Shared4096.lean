module
public import GapReserve

@[expose] public section


/-! The twin window ends at 2x+2 while the gap experiment reaches
2x+156. Extend the error estimate to the latter cutoff before using
one budget in both calculations. -/
namespace SingleBase.PrimeTickets
open Finset SieveKit ShiftTransfer
noncomputable section

set_option exponentiation.threshold 8192


end
end SingleBase.PrimeTickets

namespace PrimeWindows.Gap
open PrimeWindows.Benchmark Finset SieveKit ShiftTransfer ShiftTest SingleBase
noncomputable section



end
end PrimeWindows.Gap
