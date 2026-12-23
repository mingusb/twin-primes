/-
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math
-/
module

public import Mathlib.Algebra.Order.Archimedean.Real.Hom
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Algebra.Ring.IsFormallyReal
public import Mathlib.AlgebraicTopology.SimplexCategory.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Submission.PrimeGapsTheory.Analysis.Simplex

import Submission.PrimeGapsTheory.Tactic.PaperTag

/-!
# Positive-definite Gram matrices

Positive-definiteness results for Gram matrices of square-integrable functions and their
marginals on simplices.

## Main definitions

* `PrimeGaps.marginal`: A one-coordinate marginal on a simplex.
* `PrimeGaps.Jfunctional`: The bilinear integral of two marginals.
* `PrimeGaps.A2`: The Gram matrix obtained by summing the marginal bilinear forms.

## Main results

* `lem_A1_posdef`: A scaled Gram matrix of linearly independent functions is positive definite.
* `PrimeGaps.main_A2_posDef`: The marginal quadratic form is positive on nonzero coefficients.
* `PrimeGaps.main_A2_PosDef_matrix`: The marginal Gram matrix is positive definite.
-/

@[expose] public section

open scoped Matrix

open MeasureTheory Matrix

namespace MainTheoremHelpers






end MainTheoremHelpers

open MainTheoremHelpers

namespace MeasureTheory


end MeasureTheory

open scoped PrimeGaps

open Finset

namespace PrimeGaps











end PrimeGaps
