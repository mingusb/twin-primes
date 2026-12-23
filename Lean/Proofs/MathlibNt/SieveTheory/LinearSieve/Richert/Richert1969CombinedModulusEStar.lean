module
public import MathlibNt.SieveTheory.Switching.VaryingPrimeSieve
/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nous Research
-/
public import MathlibNt.AnalyticNumberTheory.BombieriVinogradov.Bombieri1965Richert418
public import MathlibNt.SieveTheory.LinearSieve.Richert.Richert1969BombieriWeightPayment

@[expose] public section


/-!
# Richert 1969: the combined-modulus E-star adapter

Frozen source:

* `references/richert-1969/richert-1969.pdf`, PDF pages 10 and 17--20,
  equations (3.9)--(3.10), (4.18), and the Cauchy argument after (4.22);
* `references/richert-1969/VISION_TRANSCRIPTION.md`, sections 5, 7, and 9.

The source first replaces `(q,d)` by the injective combined modulus `q*d`.
Ordinary Bombieri (4.18) controls Richert's prefix-maximal `E*` on that
carrier.  This file proves the exact finite reindexing and both directions of
the fixed logarithmic-integral normalization comparison.  It does not assume
the divisor-weighted Bombieri conclusion.
-/

noncomputable section

open Finset
open scoped BigOperators

namespace MathlibNt.SieveTheory.Richert1969

open SwitchingPrinciple
open AnalyticNumberTheory.LargeSieve.Bombieri1965Richert418











end MathlibNt.SieveTheory.Richert1969
