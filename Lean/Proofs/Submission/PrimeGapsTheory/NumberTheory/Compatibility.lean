/-
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math
-/
module

public import Mathlib.Data.Nat.ChineseRemainder
public import Submission.PrimeGapsTheory.NumberTheory.Admissible
public import Submission.PrimeGapsTheory.Sieve.PermissibleSupport.FunctionW
import Submission.PrimeGapsTheory.Tactic.PaperTag

/-! # Compatible residues for the `W`-trick

A residue `v₀` is compatible with a finite set `H` modulo `W` when `v₀ + h` is coprime to `W`
for every `h ∈ H`. For an admissible `H` such a residue always exists below `W N`, which is what
makes the `W`-trick available.

## Main definitions

* `Finset.CompatibleWith`: `H.CompatibleWith W v₀` says `v₀ + h` is coprime to `W` for `h ∈ H`.

## Main results

* `Finset.Admissible.exists_compatibleWith`: an admissible `H` admits a compatible `v₀ < W N`.

## Implementation notes

The arguments of `Finset.CompatibleWith` are ordered so that, for fixed `H` and `W`, the partial
application `H.CompatibleWith W` is a predicate on `ℕ`.
-/

@[expose] public section

open PrimeGaps

namespace Finset




end Finset

open Nat Finset

namespace Finset.Admissible

open scoped sieveModulus



end Finset.Admissible
