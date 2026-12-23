module
public import MathlibNt.SieveTheory.LinearSieve.DimensionOneLowerFactor
/-
Copyright (c) 2026.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nous Research
-/
public import MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiContinuousLowerFactorSecondInterval

@[expose] public section


/-!
# Suzuki's second lower interval and the Jurkat--Richert factor

This module isolates the analytic identification of Suzuki's source bracket on
`4 ≤ s ≤ 6` with the production Jurkat--Richert kernel.  The source amplitude
is kept symbolic; identifying it with the standard dimension-one factor is
explicitly conditional on `A = 2 * exp γ`.
-/

namespace MathlibNt.SieveTheory

open MeasureTheory intervalIntegral
open SuzukiFiniteContinuousLayers
open SwitchingPrinciple

noncomputable section








end


end MathlibNt.SieveTheory
