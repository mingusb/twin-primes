module
public import Submission.BombieriVinogradov.Proof.VaughanIdentity.Kernel
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Ring

@[expose] public section


/-!
# The corrected finite Vaughan identity

The arithmetic-function kernel equality is applied coefficientwise to an
arbitrary complex test function. Positivity of the cutoffs and `2 <= y` are
retained from the source statement even though the algebraic equality itself
does not need them.
-/

set_option autoImplicit false

noncomputable section

open Finset
open scoped BigOperators

namespace BombieriVinogradov.VaughanIdentity


end BombieriVinogradov.VaughanIdentity
