/-
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math
-/
module


public import Submission.PrimeGapsTheory.NumberTheory.PrimeCountingZMod

/-!
# The Prime Counting Function in Arithmetic Progressions, restricted to a Subset

This file extends `PrimeGapsTheory.NumberTheory.PrimeCountingZMod` by restricting prime counts
to a fixed subset `S : Set ℕ`.

The natural-number API consists of predicates and finite sets used to describe the counted primes.
The counting functions themselves take real bounds and are defined directly with `Set.ncard`, so
they apply to arbitrary subsets without a decidable-membership hypothesis.

## Main definitions

* `Nat.PrimeWithin n S` — predicate “`n` is prime and `n ∈ S`”.
* `Nat.PrimeZModWithin n q a S` — the same predicate with the congruence `n ≡ a (mod q)`.
* `Nat.primesBelowWithin`, `Nat.primesLEWithin` — finite sets of primes in `S`.
* `Nat.primesBelowZModWithin`, `Nat.primesLEZModWithin` — their congruence-restricted
  analogues.
* `Real.primeCountingWithin x S` — the number of primes at most `x` in `S`.
* `Real.primeCountingZModWithin x q a S` — the number also congruent to `a` modulo `q`.

The notations `π[S](x)` and `π[S](x; q, a)` are scoped to the `Real` namespace.

## Main results

* `Real.primeCountingWithin_eq_nat_card` and
  `Real.primeCountingZModWithin_eq_nat_card` express the counts as subtype cardinalities.
* `Real.primeCountingWithin_eq_card_finset_range` and
  `Real.primeCountingZModWithin_eq_card_finset_range` give finite-range formulas.
* The `…_univ`, `…_inter_setOf_prime`, and `…_setOf_prime` lemmas relate restricted
  counting to unrestricted counting.
* `Real.primeCountingZModWithin_one_eq_primeCountingWithin` removes the vacuous
  modulus-one condition.
-/

@[expose] public section

open Nat Finset

/-- A natural number `n` is prime *with respect to a subset* `S` if `n` is prime and
`n` lies in `S`. -/
@[pp_nodot]
public def Nat.PrimeWithin (n : ℕ) (S : Set ℕ) : Prop := n.Prime ∧ n ∈ S

/-- A natural number `n` is prime *with respect to* `S` *and to the residue class* `a`
*modulo* `q` if `n` is prime, congruent to `a` modulo `q`, and lies in `S`. -/
@[pp_nodot]
public def Nat.PrimeZModWithin (n q : ℕ) (a : ZMod q) (S : Set ℕ) : Prop := n.PrimeZMod q a ∧ n ∈ S

namespace Nat

instance instDecidablePredPrimeWithin (S : Set ℕ) [DecidablePred (· ∈ S)] :
    DecidablePred (fun x ↦ PrimeWithin x S) := fun _ ↦ instDecidableAnd

instance instDecidablePredPrimeZModWithin (q : ℕ) (a : ZMod q) (S : Set ℕ)
    [DecidablePred (· ∈ S)] : DecidablePred (fun x ↦ PrimeZModWithin x q a S) :=
  fun _ ↦ instDecidableAnd


variable {p k n q : ℕ} {a : ZMod q} {S : Set ℕ}





variable [DecidablePred (· ∈ S)]









































































end Nat

namespace Real

section

variable (x : ℝ) (q : ℕ) (a : ZMod q) (S : Set ℕ)

/-- The number of primes at most `x` lying in `S`. -/
public noncomputable def primeCountingWithin : ℕ :=
  {p : ℕ | p.Prime ∧ p ∈ S ∧ p ≤ x}.ncard

/-- The number of primes at most `x` lying in `S` and in the residue class `a`
modulo `q`. -/
public noncomputable def primeCountingZModWithin : ℕ :=
  {p : ℕ | p.Prime ∧ (p : ZMod q) = a ∧ p ∈ S ∧ p ≤ x}.ncard

/-- Write `π[S](x; q, a)` for `Real.primeCountingZModWithin x q a S`. -/
scoped[Real] notation "π[" S "](" x "; " q ", " a ")" =>
  Real.primeCountingZModWithin x q a S

/-- Write `π[S](x)` for `Real.primeCountingWithin x S`. -/
scoped[Real] notation "π[" S "](" x ")" => Real.primeCountingWithin x S







variable [DecidablePred (· ∈ S)]





end

@[simp]
lemma primeCountingZModWithin_univ (x : ℝ) (q : ℕ) (a : ZMod q) :
    π[Set.univ](x; q, a) = π(x; q, a) := by
  simp [Real.primeCountingZModWithin, Real.primeCountingZMod]

@[simp]
lemma primeCountingZModWithin_one_eq_primeCountingWithin {x : ℝ} {a : ZMod 1} {S : Set ℕ} :
    π[S](x; 1, a) = π[S](x) := by
  simp [Real.primeCountingWithin, Real.primeCountingZModWithin, eq_iff_true_of_subsingleton]

@[simp]
lemma primeCountingWithin_univ (x : ℝ) : π[Set.univ](x) = π(x) := by
  rw [← primeCountingZModWithin_one_eq_primeCountingWithin
    (x := x) (a := (0 : ZMod 1)) (S := Set.univ),
    primeCountingZModWithin_univ, primeCountingZMod_one_eq_primeCounting]





end Real
