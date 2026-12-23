module
public import AnalyticNumberTheory.Sieve.WeightedPan
public import AnalyticNumberTheory.Sieve.VaughanIdentity
public import Mathlib.Data.ZMod.Basic
public import AnalyticNumberTheory.LargeSieve.CharacterIndicators
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.GroupTheory.Exponent
public import Mathlib.Data.ZMod.Units

@[expose] public section


/-! # AnalyticNumberTheory.Sieve.PanMeanValueBody

## Finite reductions for weighted Pan mean values

This module supplies reductions toward `PanMeanValueUniform`
(`WeightedPan.lean`), following Liu 2022 §II--§III:

- Sections 1--2 absorb a coprime scaling factor `a` into the residue
  class: `π(y;a,q,l) = π(y/a;q,l·a⁻¹)`. The Pan expression becomes
  a weighted sum of ordinary arithmetic-progression prime counts.
- Section 3 proves nonnegativity and maximum-to-sum bounds for
  `panMaxL` and `panMaxY`.
- Sections 4--5 record Type I, Type II, and main-term input propositions
  and prove the finite character-expansion/Cauchy--Schwarz reductions.

Section 1 defines `natInvMod q a` and proves
`a·p ≡ l [MOD q] ⟺ p ≡ natInvMod q a · l [MOD q]` for `(a,q)=1`.
Section 2 uses this and `a·p ≤ y ⟺ p ≤ y/a` for positive `a` to prove
`primesInAPBelow y a q l
 = primesInAP (y/a) q (natInvMod q a · l % q)`.
The counting bijection is the identity on `p`.
Consequently the distribution error is
`π(y/a;q,l·a⁻¹) − li(y/a)/φ(q)`, with natural division in the
prime-count cutoff and real division in the main-term argument.
Here `li` denotes the project's `x/log x` proxy.

The weighted sum becomes
`Σ_{1≤a≤X} [a.Coprime q]·f(a)·(π(y/a;q,l·a⁻¹) − li(y/a)/φ(q))`
plus the explicitly separated `a = 0` term. This is an exact identity,
not an asymptotic error term.

Related inputs include the Farey-point large sieve
`LargeSieve.Multiplicative.largeSieveRationalPoints`, the per-modulus
character bound `characterSieveModulus_le`, Vaughan's identity
(`Sieve.VaughanIdentity`), and the squarefree weight identity
`3^{ω(q)} = Σ_{d|q} 2^{ω(d)}` in `WeightedPan`.

The Type I and Type II reductions are conditional:
`PanTypeIWeightedBound.of_characterMeanValue` and
`PanTypeIIWeightedBound.of_characterMeanValue` require their
respective character-mean inputs. The later square-mean reductions
do not prove those analytic inputs or an unrestricted uniform
all-character bound. Further assembly is in `PanAssembly.lean`;
the main-term distinction is described in `PanMainTerm.lean`.
-/

namespace AnalyticNumberTheory.Sieve

open Finset Real

open scoped Classical
open scoped ArithmeticFunction
open scoped ArithmeticFunction.Moebius
open scoped ArithmeticFunction.omega

/-! ## 1. Inverse residues and congruence cancellation modulo q -/





/-! ## 2. Absorbing a as in Liu §II: scaled counts and weighted errors -/



/-! ## 3. Maximum bounds for panMaxL and panMaxY -/


/-! ## 4. Type I, Type II, and main-term input propositions

After a-absorption, the classical argument (Liu 2022 §III;
Halberstam--Richert 1974 Ch. 10) separates Vaughan V1 with `d ≤ u`,
V3 with `d > u, e > v`, and the signed small/middle/main-term
contribution involving `li` and the middle Vaughan term.
The `def ... : Prop` declarations below record bounds as explicit
analytic inputs; defining them does not prove them.

The relevant analytic ingredients are the Farey-point large sieve
`LargeSieve.Multiplicative.largeSieveRationalPoints`, the per-modulus
character bound `characterSieveModulus_le`, Vaughan's identity in
`Sieve.VaughanIdentity`, and prime-distribution main-term estimates.
The pure-`li` bound below is deliberately coarse and does not replace
the signed classical main-term estimate.
-/


/-! ## 5. Type I reduction to a character mean

The finite chain for the small-factor V1 piece (`d ≤ u`) is:

```text
apV1 -- charSum_ap --> V_χ(y,u) = Σ_{n≤y} vaughanFirst(n,u)·χ(n)
     -- |apV1| ≤ φ(q)⁻¹·Σ_χ ‖V_χ‖, |χ(l)| = 1 --> termwise triangle bound
     -- residue-independent bound --> panPieceMaxL ≤ panTypeIDistributionSum
     -- maximum over y --> panPieceMaxY ≤ panTypeIMeanValueMaxY
     -- nonnegative weights --> PanTypeICharacterMeanValue → PanTypeIWeightedBound.
```

The only analytic input to this implication is
`PanTypeICharacterMeanValue`. The classical approach uses a
multiplicative large-sieve mean for `Σ_χ‖V_χ‖²` and
Cauchy--Schwarz (Liu 2022 §III Lemma 1; HR 1974 Ch. 10).
The implication does not assert that the input holds without
the required analytic and support conditions.
-/
noncomputable section







/-! ## 5.1 Type I square-mean reduction

The proposed analytic chain (Liu 2022 §III Lemma 1; HR 1974 Ch. 10) is

```text
Σ_{q≤Q} μ²(q)·3^{ω(q)}·max_{y≤xX}
  Σ_{1≤a≤X} |f(a)|/|log(y/a)|·Σ_χ ‖V_χ(y/a)‖
≤ Σ_{q≤Q} μ²(q)·3^{ω(q)}·√φ(q)·max_{y≤xX}
  Σ_{1≤a≤X} |f(a)|/|log(y/a)|·√(Σ_χ ‖V_χ(y/a)‖²).
```

The inequality follows from Cauchy--Schwarz and the character count
`φ(q)`. A further logarithmic-saving bound would require a
multiplicative large-sieve mean, a square-sum estimate for
`vaughanFirst`, totient-weight estimates, and the outer `(y,a)` sum.

This section proves the finite components:
`panTypeI_charAbsSum_le_cs`, using
`DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity`;
`panTypeIDistributionSum_le_csWeighted`;
`panTypeIMeanValueMaxY_le_charSqrtMeanMaxY`;
`panTypeI_weight_nonneg`;
`panTypeICharSqrtMeanMaxY_le_of_abs_le_one`; and
`PanTypeICharacterMeanValue.of_sieveBound`.
The input is `panTypeICharMeanSieveBound`, with the separate
square-mean proposition `panTypeICharSquareMeanBound`.

Primitive-character decomposition and Gauss sums are essential in
the classical Bombieri--Davenport theorem. Directly summing
all-character Parseval bounds does not work: for `a_n ≡ 1`,
`Q = 2`, and large `N`,
`Σ_q (q/φ(q))Σ_χ |S(χ)|² ≈ 3N²/2`,
whereas `C(N,1/4)·N = (N+64)·N`.
See `Multiplicative.lean`; the all-character input is not a
consequence of the primitive-character theorem alone.
-/


/-! ## 5.2 Type II character and square-mean reductions

For V3 with `u < d, v < e`, the finite chain parallels §§5--5.1,
replacing `apV1`, `vaughanFirst`, and `panTypeI*` by
`apV3`, `vaughanThird`, and `panTypeII*`:

```text
apV3 -- charSum_ap --> V_χ(y,u,v) = Σ_{n≤y} vaughanThird(n,u,v)·χ(n)
     -- |apV3| ≤ φ(q)⁻¹·Σ_χ ‖V_χ‖ --> termwise triangle bound
     -- residue-uniform bound --> panPieceMaxL ≤ panTypeIIDistributionSum
     -- maximum over y --> panPieceMaxY ≤ panTypeIIMeanValueMaxY
     -- nonnegative weights --> PanTypeIICharacterMeanValue → PanTypeIIWeightedBound
     -- Cauchy--Schwarz, character count φ(q) --> panTypeIICharSqSum / panTypeIICharSqrtMeanMaxY
     -- panTypeIICharMeanSieveBound --> PanTypeIICharacterMeanValue.of_sieveBound.
```

The remaining analytic input is `panTypeIICharMeanSieveBound`.
The classical bilinear route combines a multiplicative large-sieve
mean for `Σ_χ‖V_χ‖²`, a square-sum bound for `vaughanThird`,
and Cauchy--Schwarz in `q` (Liu 2022 §III; Montgomery 1971 Ch. 1).
All finite implications here are conditional on that input.
-/





end

end AnalyticNumberTheory.Sieve
