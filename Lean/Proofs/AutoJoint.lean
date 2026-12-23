module
public import AutoResume
public import Mathlib.Data.Finset.Max

@[expose] public section


/-! Arbitrary certified relations on finite tables, including non-monotone
ones. Keep the joint support until the last operation. Projection too early
can discard a dependence that a later fact will need. -/
namespace AutoStack
open Finset

variable {α : Type*} {realized : α}

structure Test (realized : α) where
  check : α → Bool
  valid : check realized = true





variable {d : Finset α}







end AutoStack
