module
public import ShiftSplit
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt

@[expose] public section


/-! Heath-Brown's identity, on actual integers with Dirichlet convolution.
Here zeta is the constant-one arithmetic function on positive inputs and
the unit is the point mass at 1. -/
namespace PrimeWindows.FixedShift
open Finset Filter Real
noncomputable section
open scoped ArithmeticFunction
open scoped ArithmeticFunction.zeta

abbrev AF := ArithmeticFunction ℝ











end
end PrimeWindows.FixedShift
