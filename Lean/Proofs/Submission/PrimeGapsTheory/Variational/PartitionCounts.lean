/-
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math
-/
module

public import Mathlib.Analysis.Normed.Ring.Basic
public import Submission.PrimeGapsTheory.Sieve.MaynardG
import Submission.PrimeGapsTheory.Tactic.PaperTag

/-!
# Support stratification of `piAntidiag` sums

Sums over tuples with a fixed total can be regrouped according to the size of their positive
support.

## Main definitions

* `posSum`: The weighted sum over positive tuples with a fixed total.

## Main results

* `lem_partition_count`: The factorial-weighted support-stratification identity.
* `lem_partition_count_piantidiag_support`: The general weighted support-stratification identity.
* `lem_multinomial_Pj`: The multinomial expansion of `(∑ i, t i ^ j) ^ b`.
-/

@[expose] public section

open scoped Finset
open scoped Nat


open Finset

namespace PrimeGaps
















open scoped BigOperators












end PrimeGaps
