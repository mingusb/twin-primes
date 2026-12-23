/-
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math
-/
module

public import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
public import Mathlib.NumberTheory.LSeries.HurwitzZetaValues

import Submission.PrimeGapsTheory.Tactic.PaperTag

/-!
# Euler products

Euler-product identities for zeta values and Möbius divisor sums.

## Main definitions

* `zetaTwo`: The value of the zeta function at two.

## Main results

* `eulerProduct_zetaTwo`: The Euler product for `ζ(2)`.
-/

@[expose] public section

open Real

open scoped BigOperators
open Filter Topology

namespace Complex


end Complex

namespace PrimeGaps





/-- The series `∑_{n ≥ 1} 1/n^2` defining `zeta(2)` converges. -/
@[pg_tag "bg246" "slem_zeta_2_euler_product"]
theorem summable_zetaTwo : Summable (fun n : ℕ ↦ 1 / (n : ℝ) ^ 2) :=
  Real.summable_one_div_nat_pow.mpr (by norm_num)




end PrimeGaps
