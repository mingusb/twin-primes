module
public import Mathlib.NumberTheory.LSeries.PrimesInAP
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section


/-! A lower bound along unbounded dyadic intervals from Mathlib's pole
estimate in an arithmetic progression. The elementary summation below
uses only positivity and the contribution from higher prime powers. -/
namespace PrimeBlocks
open Finset ArithmeticFunction vonMangoldt LSeries
noncomputable section
variable {q : ℕ} (a : ZMod q)










end
end PrimeBlocks
