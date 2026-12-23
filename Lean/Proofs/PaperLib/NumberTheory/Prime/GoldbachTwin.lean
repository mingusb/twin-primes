module

public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.Order.Filter.Defs

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Order.Interval.Finset.Nat

/-!
# Goldbach's Conjecture, Twin Primes, and Dubner's Conjecture

This module introduces canonical foundational definitions and unconditional equivalences for twin
primes, twin prime members, binary Goldbach representations, the Goldbach conjecture, the twin prime
conjecture, and Dubner's both-twin Goldbach conjecture.

Every theorem in this module is proved unconditionally under standard Lean axioms
(`{propext, Classical.choice, Quot.sound}`).

## Main definitions

- `PaperLib.Nat.IsLowerTwinPrime`, `PaperLib.Nat.IsUpperTwinPrime`: predicates for lesser and
  greater twin primes.
- `PaperLib.Nat.IsTwinPrimeMember`, `PaperLib.Nat.twinPrimeMemberSet`,
  `PaperLib.Nat.twinPrimeMemberCount`: twin prime member predicate, set, and counting function
  $\pi_{\mathcal{T}}(n) = \#\{1 \le t \le n : t \in \mathcal{T}\}$.
- `PaperLib.Nat.IsGoldbachSum`, `PaperLib.Nat.GoldbachConjecture`: binary Goldbach sum predicate
  and the binary Goldbach conjecture.
- `PaperLib.Nat.TwinPrimeConjecture`: canonical twin prime conjecture.
- `PaperLib.Nat.IsDubnerSum`, `PaperLib.Nat.DubnerConjecture`: Dubner sum predicate and Dubner's
  both-twin Goldbach conjecture.

## Main results

- `PaperLib.Nat.isUpperTwinPrime_iff_exists`, `PaperLib.Nat.isUpperTwinPrime_add_two_iff`,
  `PaperLib.Nat.isTwinPrimeMember_iff_three_le`: structural characterizations of twin prime
  members.
- `PaperLib.Nat.twinPrimeMemberCount_eq_count`, `PaperLib.Nat.monotone_twinPrimeMemberCount`,
  `PaperLib.Nat.twinPrimeMemberCount_le_primeCounting`,
  `PaperLib.Nat.twinPrimeMemberCount_le_two_mul_count_lower`: counting bounds for
  $\pi_{\mathcal{T}}(n)$.
- `PaperLib.Nat.goldbachConjecture_iff_two_mul`: even-index characterization of Goldbach's
  conjecture.
- `PaperLib.Nat.twinPrimeConjecture_iff_forall`,
  `PaperLib.Nat.twinPrimeConjecture_iff_infinite_members`,
  `PaperLib.Nat.twinPrimeConjecture_iff_tendsto_count`: equivalent formulations of the twin prime
  conjecture.
- `PaperLib.Nat.isGoldbachSum_of_even_le_4208`, `PaperLib.Nat.DubnerConjecture.twinPrimeConjecture`,
  `PaperLib.Nat.DubnerConjecture.goldbachConjecture`,
  `PaperLib.Nat.DubnerConjecture.goldbach_and_twinPrime`: exhaustive verification up to `4208` and
  unconditional implications from Dubner's conjecture to both Goldbach's conjecture and the twin
  prime conjecture.

## References

- G. H. Hardy and E. M. Wright, *An Introduction to the Theory of Numbers*, 6th ed., Oxford
  University Press, 2008, doi:10.1093/oso/9780199219858.001.0001.
- G. H. Hardy and J. E. Littlewood, "Some problems of 'Partitio numerorum'; III: On the expression
  of a number as a sum of primes", *Acta Mathematica* 44 (1923), 1–70,
  doi:10.1007/bf02403921.
- H. L. Montgomery and R. C. Vaughan, *Multiplicative Number Theory I: Classical Theory*, Cambridge
  Studies in Advanced Mathematics 97, Cambridge University Press, 2007,
  doi:10.1017/cbo9780511618314.
- P. Ribenboim, *The New Book of Prime Number Records*, Springer-Verlag, New York, 1996,
  doi:10.1007/978-1-4612-0759-7.
-/

public section

open Filter

namespace PaperLib.Nat

/-! ### 1. Twin Primes and Twin Prime Members -/

/-- A natural number `p` is a *lower twin prime* if both `p` and `p + 2` are prime. -/
def IsLowerTwinPrime (p : ℕ) : Prop :=
  p.Prime ∧ (p + 2).Prime


/-- Unfolding characterization of `PaperLib.Nat.IsLowerTwinPrime`. -/
@[simp, grind =]
theorem isLowerTwinPrime_iff {p : ℕ} :
    IsLowerTwinPrime p ↔ p.Prime ∧ (p + 2).Prime := by
  rfl

/-- Decidability instance for `PaperLib.Nat.IsLowerTwinPrime`. -/
instance instDecidablePredIsLowerTwinPrime : DecidablePred IsLowerTwinPrime :=
  fun p ↦ decidable_of_iff (p.Prime ∧ (p + 2).Prime) isLowerTwinPrime_iff.symm





/-- A natural number `p` is an *upper twin prime* if both `p` and `p - 2` are prime. -/
def IsUpperTwinPrime (p : ℕ) : Prop :=
  p.Prime ∧ (p - 2).Prime


/-- Unfolding characterization of `PaperLib.Nat.IsUpperTwinPrime`. -/
@[simp, grind =]
theorem isUpperTwinPrime_iff {p : ℕ} :
    IsUpperTwinPrime p ↔ p.Prime ∧ (p - 2).Prime := by
  rfl

/-- Decidability instance for `PaperLib.Nat.IsUpperTwinPrime`. -/
instance instDecidablePredIsUpperTwinPrime : DecidablePred IsUpperTwinPrime :=
  fun p ↦ decidable_of_iff (p.Prime ∧ (p - 2).Prime) isUpperTwinPrime_iff.symm






/-- A natural number `t` is a *twin prime member* if `t` is either a lower or an upper twin
prime. -/
def IsTwinPrimeMember (t : ℕ) : Prop :=
  IsLowerTwinPrime t ∨ IsUpperTwinPrime t

/-- Definitional unfolding of `PaperLib.Nat.IsTwinPrimeMember`. -/
lemma isTwinPrimeMember_def (t : ℕ) :
    IsTwinPrimeMember t = (IsLowerTwinPrime t ∨ IsUpperTwinPrime t) := by
  rfl


/-- Decidability instance for `PaperLib.Nat.IsTwinPrimeMember`. -/
instance instDecidablePredIsTwinPrimeMember : DecidablePred IsTwinPrimeMember :=
  fun t ↦ decidable_of_iff (IsLowerTwinPrime t ∨ IsUpperTwinPrime t) (by rw [isTwinPrimeMember_def])


































/-! ### 2. Goldbach's Conjecture, Twin Prime Conjecture, and Dubner's Conjecture -/













/-- **Twin Prime Conjecture**: there are infinitely many twin prime pairs `(p, p + 2)`. -/
def TwinPrimeConjecture : Prop :=
  Set.Infinite {p : ℕ | IsLowerTwinPrime p}


/-- Unfolding characterization of `PaperLib.Nat.TwinPrimeConjecture`. -/
theorem twinPrimeConjecture_iff :
    TwinPrimeConjecture ↔ Set.Infinite {p : ℕ | IsLowerTwinPrime p} := by
  rfl




































end PaperLib.Nat
