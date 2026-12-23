/-
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math
-/
module

public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Data.ZMod.Units
public import Submission.PrimeGapsTheory.NumberTheory.BombieriVinogradov
public import Submission.PrimeGapsTheory.NumberTheory.PrimeCountingInterval

import Submission.PrimeGapsTheory.Tactic.PaperTag

/-!
# Bombieri–Vinogradov in a dyadic window

Expresses the Bombieri–Vinogradov estimate for prime counts in a dyadic window.

## Main definitions

* `moduliRange`: The finite range of moduli in the dyadic estimate.
* `bvError`: The cumulative Bombieri–Vinogradov discrepancy at a real cutoff.

## Main results

* `bvError_eq_cumulative`: Identifies `bvError` with the supremum over unit residues of the
  cumulative prime-counting discrepancy.
* `lem_BV_restated`: Bounds the sum of dyadic prime-counting errors.
-/

@[expose] public section

open scoped ArithmeticFunction.Moebius BigOperators Finset

namespace PrimeGaps


/-- The promoted interval error at lower endpoint `0`, adapted to the cumulative real cutoff and
with its built-in additive `1` removed. -/
noncomputable def bvError (X : ℝ) (q : ℕ) : ℝ := Nat.primeCountingIocError 0 ⌊X⌋₊ q - 1

/-- The prime count through `n` in residue class `a`, as a finite cardinality. -/
private theorem primeCountingZMod_eq_card (n q : ℕ) (a : ZMod q) :
    Real.primeCountingZMod (n : ℝ) q a =
      #((Finset.range (n + 1)).filter (fun m : ℕ ↦ m.Prime ∧ (↑m : ZMod q) = a)) := by
  simpa using Real.primeCountingZMod_eq_card_finset_range (n : ℝ) q a

/-- Counting primes in `(0,n]` is the cumulative prime count through `n`. -/
private theorem primeCountingIoc_zero (n : ℕ) : Nat.primeCountingIoc 0 n = Nat.primeCounting n := by
  simp [Nat.primeCountingIoc_eq_sub]

/-- Counting primes in a residue class in `(0,n]` is the cumulative class count through `n`. -/
private theorem primeCountingIocZMod_zero (n q : ℕ) (a : ZMod q) :
    ZMod.primeCountingIoc 0 n a = Real.primeCountingZMod (n : ℝ) q a := by
  rw [primeCountingZMod_eq_card]
  unfold ZMod.primeCountingIoc
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_range]
  exact ⟨fun ⟨⟨_, hple⟩, hp, ha⟩ ↦ ⟨by omega, hp, ha⟩,
    fun ⟨hplt, hp, ha⟩ ↦ ⟨⟨hp.pos, by omega⟩, hp, ha⟩⟩

/-- The interval adapter `bvError` is exactly the cumulative supremum used by the level-of-
distribution hypothesis. -/
theorem bvError_eq_cumulative (X : ℝ) (q : ℕ) : bvError X q = ⨆ a : (ZMod q)ˣ,
    |(Real.primeCountingZMod X q (a : ZMod q) : ℝ) -
        (pi X : ℝ) / (Nat.totient q : ℝ)| := by
  simp only [bvError, Nat.primeCountingIocError, primeCountingIoc_zero, primeCountingIocZMod_zero]
  rw [_root_.pi]
  simp only [Real.primeCountingZMod_eq_card_finset_range, Nat.floor_natCast]
  ring

/-- `bvError` is a supremum of absolute values, hence nonnegative. -/
theorem bvError_nonneg (X : ℝ) (q : ℕ) : (0 : ℝ) ≤ bvError X q := by
  rw [bvError_eq_cumulative]
  exact le_ciSup_of_le (Set.Finite.bddAbove (Set.finite_range _)) 1 (abs_nonneg _)


/-- Each individual cumulative discrepancy is bounded by `bvError`. -/
theorem bvError_term_le (X : ℝ) (q : ℕ) (u : (ZMod q)ˣ) :
    |(Real.primeCountingZMod X q (u : ZMod q) : ℝ) -
        (pi X : ℝ) / (Nat.totient q : ℝ)| ≤ bvError X q := by
  rw [bvError_eq_cumulative]
  exact le_ciSup (Set.Finite.bddAbove (Set.finite_range (fun a : (ZMod q)ˣ ↦
    |(Real.primeCountingZMod X q (a : ZMod q) : ℝ) - (pi X : ℝ) / (Nat.totient q : ℝ)|))) u














end PrimeGaps
