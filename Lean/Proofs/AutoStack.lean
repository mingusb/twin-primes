module
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Order.Monotone.Basic

@[expose] public section


/-! A rule is a proved upper estimate for one named quantity in terms of
any number of the others. We allow cycles. Reapply all rules to the
improved values until none of the bounds moves. -/
namespace AutoStack
open Finset

variable {ι : Type*} [DecidableEq ι] {truth : ι → ℕ}

structure Rule (truth : ι → ℕ) where
  target : ι
  bound : (ι → ℕ) → ℕ
  mono : Monotone bound
  valid : truth target ≤ bound truth






variable [Fintype ι]








end AutoStack
