module
public import AutoJoint
public import Mathlib.Order.Interval.Finset.Nat

@[expose] public section


/-! The fast search is also an exact preprocessor for arbitrary finite
relations. It can be bypassed without changing any answer. -/
namespace AutoStack
open Finset

variable {ι : Type*} [DecidableEq ι] [Fintype ι] {truth : ι → ℕ}











end AutoStack
