module
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import MathlibNt.SieveTheory.LinearSieve.UpperRosserDensity
public import MathlibNt.SieveTheory.LiLiuPrereqWFGeometricBoxes

@[expose] public section


/-!
# Concrete lower and upper small-prime Rosser weights

Iwaniec, *A new form of the error term in the linear sieve* (1980), p.313,
defines the lower coefficient by the even-prefix cubic tests and the upper
coefficient by the odd-prefix tests. Here a prefix ending in `p` is the set
of prime factors at least `p`: its product times `p²` is the displayed cubic
expression. The level is real, so the cutoff at `D^ε` is strict, without rounding.

The small weight of p.316, Lemma 4, is this coefficient restricted to the
small sieve prime product. The finite cancellation argument is independent
of the density assertion in that lemma. No density or asymptotic estimate
is asserted here.
-/

namespace MathlibNt.SieveTheory.LiLiuPrereqWF.SmallRosser

open ArithmeticFunction Finset LiLiuPrereqWFAdmissibility
open scoped Classical




























/-! ## Finite lower-sieve direction

The following least-prime pairing is a narrow real-level adaptation of the
finite argument in `LinearSieve.lean`, not an import of its analytic closure.
-/











/-! ## Concrete upper small weight -/

























/-! ## Finite upper-sieve direction -/










end MathlibNt.SieveTheory.LiLiuPrereqWF.SmallRosser
