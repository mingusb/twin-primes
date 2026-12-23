module
public import GapInsertion
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section


/-! Cauchy on disjoint sets. The inputs use the same scale for the
mass, the second mass and the signed linear error. -/
namespace PrimeWindows.Gap.Split
open Finset Classical
noncomputable section


def expense (v p : ℝ) := Real.sqrt (34*v*p)





end
end PrimeWindows.Gap.Split
