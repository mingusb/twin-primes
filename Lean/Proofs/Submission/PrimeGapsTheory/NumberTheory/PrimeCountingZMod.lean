/-
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math
-/
module


public import PrimeNumberTheoremAnd.Defs

/-!
# The Prime Counting Function in Arithmetic Progressions

This file develops the API for counting primes in a fixed congruence class. Given a real bound
`x`, a modulus `q : ℕ`, and a residue `a : ZMod q`, we count primes `≤ x` that are congruent
to `a` mod `q`.

## Main definitions

* `Nat.PrimeZMod n q a` — predicate "`n` is prime and `n ≡ a (mod q)`".
* `Nat.primesBelowZMod n q a` — `Finset` of primes `< n` lying in the class `a` mod `q`.
* `Nat.primesLEZMod n q a` — `Finset` of primes `≤ n` lying in the class `a` mod `q`;
  definitionally `Nat.primesBelowZMod (n + 1) q a`.
* `Real.primeCountingZMod x q a` — the number of primes at most `x` in the residue class `a`.

## Notation

* `π(x; q, a)` denotes `primeCountingZMod x q a`.
* `π(x)` denotes `primeCounting x`.

Both notations are scoped to the `Real` namespace.

## Main results

* `Real.primeCountingZMod_eq_nat_card` — the counting function as the cardinality of a subtype.
* `Real.primeCountingZMod_eq_card_finset_range` — the corresponding finite-range formula.
* `Real.primeCountingZMod_one_eq_primeCounting` — modulus one recovers `pi`.
-/

@[expose] public section

open Nat Finset

section PrimeZMod

/-- A natural number `n` is prime with respect to `a` modulo `q` if `n` is a prime number and is
congruent to `a` modulo `q`. -/
@[pp_nodot]
public def Nat.PrimeZMod (n q : ℕ) (a : ZMod q) : Prop := n.Prime ∧ n = a

namespace Nat

instance instDecidablePredPrimeZMod (q : ℕ) (a : ZMod q) :
    DecidablePred (fun x ↦ PrimeZMod x q a) := fun _ ↦ instDecidableAnd

end Nat

end PrimeZMod

section PrimeSetsZMod

namespace Nat

variable {p k n q : ℕ} {a : ZMod q}






































end Nat

end PrimeSetsZMod

section PrimeCountingZMod

namespace Real

/-- The number of primes at most `x` in the residue class `a` modulo `q`. -/
public noncomputable def primeCountingZMod (x : ℝ) (q : ℕ) (a : ZMod q) : ℕ :=
  {p : ℕ | p.Prime ∧ (p : ZMod q) = a ∧ p ≤ x}.ncard

/-- Write `π(x; q, a)` for `Real.primeCountingZMod x q a`. -/
scoped[Real] notation "π(" x "; " q ", " a ")" => Real.primeCountingZMod x q a

/-- Write `π(x)` for the prime-counting function `pi x`. -/
scoped[Real] notation "π(" x ")" => pi x

lemma primeCountingZMod_def (x : ℝ) (q : ℕ) (a : ZMod q) :
    π(x; q, a) = {p : ℕ | p.Prime ∧ (p : ZMod q) = a ∧ p ≤ x}.ncard := rfl



lemma primeCountingZMod_eq_card_finset_range (x : ℝ) (q : ℕ) (a : ZMod q) :
    π(x; q, a) = #{p ∈ Finset.range (⌊x⌋₊ + 1) | (p : ℕ).Prime ∧ (p : ZMod q) = a} := by
  rw [primeCountingZMod_def, ← Set.ncard_coe_finset]
  congr 1
  ext p
  grind [Nat.le_floor_iff', Nat.Prime.ne_zero]

@[simp]
lemma primeCountingZMod_one_eq_primeCounting {x : ℝ} {a : ZMod 1} : π(x; 1, a) = π(x) := by
  rw [primeCountingZMod_eq_card_finset_range]
  simp [_root_.pi, primeCounting, primeCounting', count_eq_card_filter_range,
    Subsingleton.elim (α := ZMod 1) _ 0]

end Real

end PrimeCountingZMod
