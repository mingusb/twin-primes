/-
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math
-/
module

public import Mathlib.RingTheory.Radical.NatInt
public import Submission.PrimeGapsTheory.ArithmeticFunction.LYTransform.Basic
public import Submission.PrimeGapsTheory.Arithmetic.ConvergentSums

import Submission.PrimeGapsTheory.ForMathlib.NumberTheory.ArithmeticFunction.Moebius
import Submission.PrimeGapsTheory.Tactic.PaperTag

/-!
# Substitution into the distinguished transform

Establishes the coordinatewise Möbius identities used to substitute the primary transform into
the distinguished transform.

## Main results

* `lem_ym_substitute_y`: Gives the substitution formula for the distinguished transform.
-/

@[expose] public section

open scoped ArithmeticFunction.Moebius ArithmeticFunction.detotient

namespace PrimeGaps
open ArithmeticFunction UniqueFactorizationMonoid

namespace MaynardSubstitute

variable {k : ℕ} (lam : (Fin k → ℕ) →₀ ℝ) (m : Fin k)










section InnerHelpers







end InnerHelpers






end MaynardSubstitute

end PrimeGaps
