module
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import MathlibNt.SieveTheory.LiLiuPrereqWFAdmissibility
public import MathlibNt.SieveTheory.LiLiuPrereqWFBoxFamily

@[expose] public section


/-!
# Real endpoint dilation and the small-weight support budget

Iwaniec's lower endpoints are dilated by `b ↦ b^(1+θ)`. Raising the
prefix-square inequalities to this power gives a budget `D^(1+θ)` for
the actual prime upper endpoints. A fixed small-prime weight at level
`D^ε` can then be placed in the larger factor for every split of the
single, fixed external level `D^(1+ε+θ)`.

The small weight is an actual supplied arithmetic function, not a sieve
conclusion record. This module does not construct the Rosser small weight
or assert its sieve direction or density.
-/

namespace MathlibNt.SieveTheory.LiLiuPrereqWF

open ArithmeticFunction Finset LiLiuPrereqWFBoxAllocation
open LiLiuPrereqWFAdmissibility







end MathlibNt.SieveTheory.LiLiuPrereqWF
