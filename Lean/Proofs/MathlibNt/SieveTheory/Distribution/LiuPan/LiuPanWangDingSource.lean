module
public import MathlibNt.SieveTheory.Liu.LogarithmicIntegral.LiuTrueLiPan

@[expose] public section


/-!
# Canonical Pan--Wang--Ding source theorem interface

This module records the weighted aggregate residue-class interface motivated by
Corollary (2.30) of Pan--Ding--Wang (1975), deduced there from Theorem 2
(1.2).  The corollary carries the squarefree modulus weight
`3^ν(q) |μ(q)|` and is uniform over coefficient functions with `|f(a)| ≤ 1`;
hence varying Chen sources are compatible with its quantifier order.  The
source gives the concrete choice `B = 2A + 24`; the interface below
existentially weakens that value.

The endpoint interface below uses only `y = x = N`, which is the sole prefix
consumed by Liu's `eqn-r` lane.  This avoids the previous, unsupported
strengthening to every small natural prefix.  Two source-correspondence bridges
remain separate: the zero-extended `liuWeight` must be identified with a source
interval `log^(2B) N < A₁ ≤ a ≤ A₂ < N^(1-ε)`, and the paper's unspecified
additive normalization of `li` must be related to the chosen normalization.

The analytic theorem itself remains an explicit proposition.  No primitive-
character `L¹` majorant is inferred from it: such a majorant is strictly
stronger and suffers a genuine weighted-conductor resonance obstruction.
-/

open scoped BigOperators

namespace MathlibNt.SieveTheory.LiuWeight

open Filter Finset


























end MathlibNt.SieveTheory.LiuWeight
