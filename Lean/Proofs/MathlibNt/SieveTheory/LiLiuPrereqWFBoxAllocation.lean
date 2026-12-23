module
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Data.List.Induction
public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section


/-!
# The numerical two-box allocation core

This is the finite numerical induction in the proof of Lemma 1, p. 312, of
H. Iwaniec, *A new form of the error term in the linear sieve* (1980).
It does not assert the full lemma's admissibility geometry or construct sieve weights.

Every occurrence is assigned to exactly one box, in its original order. The input may
carry arbitrary labels, with a real weight attached to each label. In fact the numerical
argument does not require the weights to be nonnegative.
-/

namespace MathlibNt.SieveTheory.LiLiuPrereqWFBoxAllocation

variable {α : Type*}

/-- An occurrence-preserving partition into two subsequences. Each constructor puts
the new final occurrence in exactly one of the boxes, even when labels repeat. -/
inductive BoxPartition : List α → List α → List α → Prop
  | nil : BoxPartition [] [] []
  | left {left right input : List α} (a : α) :
      BoxPartition left right input →
      BoxPartition (left ++ [a]) right (input ++ [a])
  | right {left right input : List α} (a : α) :
      BoxPartition left right input →
      BoxPartition left (right ++ [a]) (input ++ [a])









end MathlibNt.SieveTheory.LiLiuPrereqWFBoxAllocation
