module
public import GapShared

@[expose] public section


/-! A single test for an arbitrary finite family of translated tuples.
Each index has its own ordinary and signed weight. All costs for the
same pair are combined before the variable-distance bound is applied. -/
namespace PrimeWindows.Gap.Multi
open Finset Classical SieveKit ShiftTransfer ShiftTest Benchmark
noncomputable section

variable {ι : Type*} {x : ℕ}






end
end PrimeWindows.Gap.Multi
