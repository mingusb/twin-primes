module
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.List
public import Mathlib.Analysis.Real.Sqrt
public import MathlibNt.SieveTheory.LiLiuPrereqWFBoxAllocation

@[expose] public section


/-!
# Iwaniec's numerical admissibility and lower-endpoint allocation

The numerical conditions are those defining `𝒟⁺` and `𝒟⁻` on p. 311 of
H. Iwaniec, *A new form of the error term in the linear sieve* (1980),
as checked in the right page of `pages/iwaniec-3.png`. The empty sequence
is admitted, as stipulated at the bottom of that page.

Here `b` assigns the **lower endpoint** to each label. Geometric-grid membership
is deliberately separate from these numerical conditions. With zero-based
indexing, upper (`true`) cubic tests occur at even indices, and lower (`false`)
tests occur at odd indices. The head restriction is retained for both sides.

The strict prefix-square estimate proves the numerical input to the two-box
induction of Lemma 1, p. 312 (`pages/iwaniec-4.png`, left page). The resulting
partition preserves occurrences, including repeated labels. No assertion that
the two subsequences retain the original parity conditions is made here.
-/

namespace MathlibNt.SieveTheory.LiLiuPrereqWFAdmissibility

open LiLiuPrereqWFBoxAllocation

variable {ι : Type*}

/-- The p. 311 cubic test, with upper/even and lower/odd zero-based parity. -/
def CubicPrefixBound (upper : Bool) (b : ι → ℝ) (D : ℝ) (input : List ι) : Prop :=
  ∀ (i : ℕ) (hi : i < input.length),
    i % 2 = (if upper then 0 else 1) →
      ((input.take i).map b).prod * b input[i] ^ 3 < D


/-- Actual numerical admissibility of a decreasing lower-endpoint sequence.
The fields are the source's inequalities, not an allocation or prefix-square
conclusion. All four conditions are vacuous on the empty sequence. -/
structure Admissible (upper : Bool) (b : ι → ℝ) (D : ℝ) (input : List ι) : Prop where
  one_le : ∀ a ∈ input, 1 ≤ b a
  decreasing : ∀ (i j : ℕ) (hi : i < input.length) (hj : j < input.length),
    i ≤ j → b input[j] ≤ b input[i]
  head_lt_sqrt : ∀ (h : 0 < input.length), b input[0] < Real.sqrt D
  cubic : CubicPrefixBound upper b D input


variable {upper : Bool} {b : ι → ℝ} {D : ℝ} {input : List ι}







end MathlibNt.SieveTheory.LiLiuPrereqWFAdmissibility
