# Analytic bounds for the three counts

Run `bash calculator/close/replay.sh` from the repository root. This project uses Lean 4.33.0-rc1 to match [goldbach-lean at 9d4c3a4](https://github.com/subfish-zhou/goldbach-lean/tree/9d4c3a4010d42aedd9e7231bf94386019cfffccc). The script checks out that revision on first use. Set `GOLDBACH_DIR` to an existing clean checkout to reuse its builds. A fresh checkout needs space for the Mathlib cache. Install the pinned toolchain with elan or put its bin directory first on PATH.

## Close products

[Spec](Strip/Spec.lean) counts primes $X<p\le 2X$ with $p+2=qr$, both factors prime, $(2X+2)^{1/4}<q\le r$, and $q^{101}\ge r^{99}$. [Theorem](Strip/Theorem.lean) proves for every $\varepsilon>0$ and all sufficiently large $X$ that the count is at most

$$
(4\log(101/99)+\varepsilon)\,2 C_2 X / \log^2 X.
$$

* [Region](Strip/Region.lean) covers every eligible prime by a product with its smaller factor in $(X^{0.495},X^{0.5+\eta}]$.
* [Mass](Strip/Mass.lean) and [Primes](Strip/Primes.lean) count all products by prime reciprocals and a moving prime interval.
* [Scale](Strip/Scale.lean) and [Ranges](Strip/Ranges.lean) choose a sieve radius just below $X^{1/4}$ and check the moduli, sizes and coprimality conditions.
* [Residue](Strip/Residue.lean) and [Square](Strip/Square.lean) bound the error at both endpoints and majorize the prime count with a nonnegative Selberg square. The constant follows by letting $\eta$ decrease to zero.

The imported results are due to the authors of [goldbach-lean](https://github.com/subfish-zhou/goldbach-lean) and its dependencies. In particular, see [the balanced distribution estimate](https://github.com/subfish-zhou/goldbach-lean/blob/9d4c3a4010d42aedd9e7231bf94386019cfffccc/MathlibNt/Wu2004MeanValue/PrimeCenteredDistribution.lean), [the Liu denominator estimate](https://github.com/subfish-zhou/goldbach-lean/blob/9d4c3a4010d42aedd9e7231bf94386019cfffccc/MathlibNt/SieveTheory/Selberg/Liu/LiuSelbergDenominatorAsymptotic.lean) and [the weighted prime reciprocal limit](https://github.com/subfish-zhou/goldbach-lean/blob/9d4c3a4010d42aedd9e7231bf94386019cfffccc/MathlibNt/SieveTheory/Arithmetic/MertensTheorem.lean). The application to this particular count is checked here. No claim of priority is made.

The main calculator uses a different Lean release. Its [replay](../replay.sh) compiles the **same source** [Spec](Strip/Spec.lean) and [ChenMatch](../ChenMatch.lean) checks the equivalence of targets by reflexivity. The two builds do not exchange compiled modules. The other estimates are detailed below.

## Three prime factors

Write $Y=2X+2$ and $M=2C_2X/\log^2 X$. [TripleSpec](Strip/TripleSpec.lean) counts the primes $X<p\le2X$ with $p+2=qrs$ for primes $Y^{3/11}<q\le r\le s$. The proof includes repeated factors. [TripleMatch](../TripleMatch.lean) identifies this count with the original calculator count.

1. [TripleRegion](Strip/TripleRegion.lean) groups $q,r$ into a single index. [Packet](Strip/Packet.lean) and [PacketSieve](Strip/PacketSieve.lean) allow that index to be composite.
2. [TripleUniform](Strip/TripleUniform.lean) covers the moving interval for $r$ by fixed intervals locally, then uses compactness. [TripleMass](Strip/TripleMass.lean) sums over $q$ with no multiplicity loss.
3. [TripleTheorem](Strip/TripleTheorem.lean) gives the following bound on the **actual count** $D$ at level $1/2$.

$
\limsup_{X\to\infty} \frac{D(X)}M
\le 4\int_{3/11}^{1/3}\frac{\log((1-2t)/t)}{t(1-t)}\,dt
=4\int_0^{1/4}\frac{\log((1+x)/(1-x))}{1-x}\,dx .
$

[TripleSub](Strip/TripleSub.lean) uses $x=(1-3t)/(1-t)$. [TripleSeries](Strip/TripleSeries.lean) encloses the right side strictly between $0.3048057866006$ and $0.3048057866013$ with a degree-20 polynomial and a pointwise error of at most $12x^{21}$. The upper bound $D\le0.304805786602M$ holds for all sufficiently large $X$. The lower endpoint bounds the **integral only**. The proposed $0.252633M$ still needs stronger distribution estimates.

## Survivors and the common inequality

[SurvivorRosser](Strip/SurvivorRosser.lean) constructs a signed lower sieve on $p+2$. [SurvivorSupport](Strip/SurvivorSupport.lean) checks the support up to $Y^{5/8}$. [SurvivorAP](Strip/SurvivorAP.lean) applies the [pinned Bombieri–Vinogradov proof](https://github.com/subfish-zhou/goldbach-lean/blob/9d4c3a4010d42aedd9e7231bf94386019cfffccc/MathlibNt/AnalyticNumberTheory/BombieriVinogradov/Bombieri1965Richert418Unconditional.lean) to moduli through $X^\theta$, for any fixed $0\le\theta<1/2$. [SurvivorWeights](Strip/SurvivorWeights.lean) includes the levels motivated by [Ratliff](https://doi.org/10.5281/zenodo.24441524). [SurvivorMatch](../SurvivorMatch.lean) checks the correspondence with the patches used for the integral estimates. [SurvivorBound](Strip/SurvivorBound.lean) still retains the signed error above $X^\theta$.

Let $J$ be the sieve main term plus that remaining signed error, as defined in [JointSpec](Strip/JointSpec.lean). In the fourth-root pool $P$ after triples are removed, $F$ counts far products and $T$ counts twins. The [combined theorem](Strip/Joint.lean) proves, for every sufficiently large $X$, every choice of levels and every $0\le f\le1$,

$
T\ge(1-f)(J-0.304805786602M)-0.08000266684M-(F-fP).
$

This bound can be negative. If a separate estimate gives $F\le fP$, one can drop the last term. For the actual counts, maximizing over $f$ alone does no better than $f=1$ by the lemma `room`. The needed advance is a bound on a prime distribution or a correlation. [JointMatch](../JointMatch.lean) checks the identity with the calculator and the implication of arbitrarily late positive scores for PaperLib’s twin prime statement. No positivity assumption enters the combined inequality.
