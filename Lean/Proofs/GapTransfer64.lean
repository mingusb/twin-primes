module
public import Shared64
public import GapRelay

@[expose] public section


/-! Convert the finite error rate into the precise term needed for
the gap certificate. The coefficient is applied to an error price,
not to the observed count or to the contribution of empty windows. -/
namespace PrimeWindows.Gap
open PrimeWindows.Benchmark SingleBase SieveKit ShiftTransfer Finset
noncomputable section




end
end PrimeWindows.Gap
