/-
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math
-/
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Submission.PrimeGapsCert.Gap246.Kernel.Folds
public import Submission.PrimeGapsCert.Gap246.Sums

import Mathlib.Algebra.Order.Group.Nat
import Mathlib.Algebra.Order.Monoid.NatCast
import Mathlib.Tactic.NormNum.Inv
import Mathlib.Tactic.NormNum.Pow

/-! # The hoisted ladder step entry

The value one row of `cert246Kernel.stepCheck` compares against the output tree, as a double sum
over the erase slots. `rowVal` names that value: the outer erase slots `0–3` of the column
against all five slots of the row, plus the outer identity slot against the row's slots
`0–3`. `stepEntryH_walk` identifies the outer walk of `cert246Kernel.stepEntryH` with the
sum over the column's used slots.

The two facts the row bodies rest on are `SlotId` (slot `4` is the identity slot) and
`SlotPrefix` (the used flags of slots `0–3` are a prefix); `cert246Kernel.dataCheck` establishes
both.
-/

@[expose] public section

namespace PrimeGaps.Gap246

open cert246Kernel
open cert246Data (slotField slotUsed slotPart2 slotTarget triIdx)

section stepEntryH

/-! ### The erase-slot facts the row bodies rest on -/

/-- The identity erase slot of signature `g`: slot `4` is used, carries halved erased part
`0` and targets `g` itself. -/
structure SlotId (eraseEnc g : ℕ) : Prop where
  used : slotUsed (slotField eraseEnc g 4) = true
  part2 : slotPart2 (slotField eraseEnc g 4) = 0
  tgt : slotTarget (slotField eraseEnc g 4) = g



/-! ### The value of one row entry -/




/-! ### The outer erase-slot walk -/


/-! ### The unhoisted slot recurrence -/




end stepEntryH

end PrimeGaps.Gap246

end
