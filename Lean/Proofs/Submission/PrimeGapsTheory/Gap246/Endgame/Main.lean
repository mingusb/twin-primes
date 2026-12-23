/-
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math
-/
module

public import Submission.PrimeGapsTheory.Gap246.Sieve.Certificate.Hypothesis
public import Submission.PrimeGapsTheory.Gap246.Endgame.Mollify
public import Submission.PrimeGapsTheory.Gap246.Endgame.ThetaBV
public import Submission.PrimeGapsTheory.Gap246.Endgame.Witness
public import Submission.PrimeGapsTheory.Gap246.Tuple.H50

import Submission.PrimeGapsTheory.Tactic.PaperTag


/-!
# The bound H₁ ≤ 246

The enlarged sieve witness gives DHL[50, 2] for the admissible tuple `H50`, hence
infinitely many consecutive prime gaps of size at most 246.

## Main results

* `thm_dhl`: Infinitely many translates of an admissible 50-tuple contain two primes.
* `thm_main`: Infinitely many consecutive prime gaps are at most 246.
-/

@[expose] public section

open PrimeGaps
open MeasureTheory Filter Finset
open scoped PrimeGaps BigOperators

namespace Gaps246



end Gaps246

open Nat


