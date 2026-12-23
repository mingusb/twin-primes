/-
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math
-/
module

public import Submission.PrimeGapsTheory.NumberTheory.PrimeCountingInterval
public import Submission.PrimeGapsTheory.Arithmetic.MobiusLcm
public import Submission.PrimeGapsTheory.Sieve.S1.CRT

import Submission.PrimeGapsTheory.Tactic.PaperTag

/-!
# Factorization and multiplicity of the sieve modulus

Establishes squarefreeness, factor encodings, multiplicity bounds, and an error majorization
for the sieve modulus.

## Main results

* `PrimeGaps.qMod_squarefree`: The sieve modulus is squarefree on permissible support.
* `multiplicity_bound`: Bounds the number of support pairs with fixed modulus.
* `sieve_error_majorization`: Majorizes the sieve error sum by a divisor-weighted modulus sum.
-/

@[expose] public section

open scoped ArithmeticFunction.Moebius Finset

open ArithmeticFunction Finset in
open scoped ArithmeticFunction.zeta in
/-- For `n ≠ 0`, `τ_r n` counts the `r`-tuples of divisors of `n` with `∏ᵢ dᵢ = n`. -/
theorem ArithmeticFunction.tau_apply_eq_card_pi_divisors {r n : ℕ} (hn : n ≠ 0) :
    (τ r) n = #{d : Fin r → n.divisors | ∏ i, (d i : ℕ) = n} := by
  rw [ArithmeticFunction.tau_apply_eq_card_finMulAntidiag]
  refine (Finset.card_bij' (fun d _ i ↦ (d i : ℕ)) (fun e he i ↦ ⟨e i, Nat.mem_divisors.mpr
      ⟨(Nat.mem_finMulAntidiag.mp he).1 ▸ Finset.dvd_prod_of_mem e (Finset.mem_univ i), hn⟩⟩)
    ?_ ?_ ?_ ?_).symm
  · exact fun d hd ↦ Nat.mem_finMulAntidiag.mpr ⟨(Finset.mem_filter.mp hd).2, hn⟩
  · exact fun e he ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Nat.mem_finMulAntidiag.mp he).1⟩
  · exact fun d _ ↦ funext fun i ↦ Subtype.ext rfl
  · exact fun e _ ↦ rfl

namespace PrimeGaps



open ArithmeticFunction
open scoped ArithmeticFunction.zeta



















end PrimeGaps
