module
public import MathlibNt.SieveTheory.LiLiuPrereqWFSmallDensity
public import Mathlib.Algebra.Order.Floor.Semiring

@[expose] public section


/-!
# Exact integer-level transport of the actual small weights

The natural level is `ceil L`, not `floor L + 1`: every test in the
coefficients is a strict comparison of an integer with the real level.
The rounded cutoff is matched using `s = log (ceil L) / log u`.
-/

namespace MathlibNt.SieveTheory.LiLiuPrereqWF.SmallRosser

open ArithmeticFunction Finset
open scoped Classical













end MathlibNt.SieveTheory.LiLiuPrereqWF.SmallRosser
