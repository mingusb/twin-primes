# Can the sieve rule out close products?

[Calculator](../docs/index.html) · [Definitions and counts](aggregate.md) · [Proof details](chen-analysis.md) · [Lean](ChenCosts.lean)

To see the calculation, set the far share to 0.8002 and the close cap to 0.08000267, select **View 23 tests** and scroll to **How many Chen primes would suffice?**

**One of three estimates is proved in Lean.** The [close-product proof](close/README.md) works for every sufficiently large interval. We proved a weaker cap on the actual three-factor count and a survivor bound that still contains a signed error. Even all three together allow zero twins. A further bound on far products would suffice.

## What would suffice?

Take primes $X<p\le 2X$. Write $G$ for the number for which $p+2$ is prime or a product of two primes both greater than $p^{3/11}$. [Green and Tao, Theorem 6.1](https://jtnb.centre-mersenne.org/item/10.5802/jtnb.538.pdf#page=20) show that there are many such primes. The calculation below asks for a specific coefficient.

Use $M=2C_2X/\log^2 X$ only as a unit of measurement. Retain a prime when every prime factor of $p+2$ is greater than $(2X+2)^{3/11}$. This is a stricter filter than either A or B in the calculator.

| In this interval | Estimate to justify for all sufficiently large $X$ | Derivation |
|---|---:|---|
| $U$, retained primes | $U\ge 0.65318M$ | [Survivor count](chen-analysis.md#survivors) |
| $D$, retained partners with exactly three factors | $D\le 0.252633M$ | [Three factors](chen-analysis.md#three-factors) |
| $N$, products $qr$ of primes with $q\le r$ and $q^{101}\ge r^{99}$ | $N\le 0.08000267M$ | [Proved in Lean](close/Strip/Theorem.lean) |

**What the new proof buys.** Lean proves $D\le0.304805786602M$ and $N\le0.08000266684M$. It proves the [joint bound](close/README.md#survivors-and-the-common-inequality) using the actual signed sum. If the proposed survivor count holds, [TripleMatch.fallback](TripleMatch.lean) now gives $G\ge0.348374213398M$ without any further triple estimate. An upper bound of 77.035% on the far share would then suffice. Both the survivor count and this share are open inputs.

The definition in [ChenCosts.Inputs](ChenCosts.lean) uses the limiting constants with arbitrary positive slack. The table rounds them outwards. The argument for $U$ uses a change to a recent preprint. This is the step most in need of independent review.

Four factors are impossible after the stricter cutoff. Every remaining prime or two-factor partner qualifies for $G$. Lean checks the direction of both inclusions for $X\ge 2048$ and the following arithmetic.

$$
P\ \ge\ G\ \ge\ U-D\ \ge\ 0.400547M,\qquad G-5N\ \ge\ 0.00053365M.
$$

Here $P$ is the number left after removing triples from the broader filter A. Write $F$ for its far products and $T$ for twin pairs. If $F/P\le0.8002$, then

$$
T=P-F-N\ \ge\ (0.1998\cdot 0.400547-0.08000267)M=0.0000266206M.
$$

[ChenMatch.strengthened](ChenMatch.lean) also checks a looser share of $0.80026$, which leaves $0.00000258778M$. The calculator displays the calculation as a trial. Entering a share does not prove it. If **all** these conditions hold together on arbitrarily late intervals, [from_share](ChenCosts.lean) yields the twin prime conjecture.

## What is missing?

Even granting all three estimates, the following allocation in forecast units fits their numerical constraints.

| Retained | Triples | A after triples | Chen count | Far products | Close products | Twins |
|---:|---:|---:|---:|---:|---:|---:|
| 0.65318 | 0.252633 | 0.400547 | 0.400547 | 0.32054433 | 0.08000267 | 0 |

This is an example of compatible **counts**, not a claim about a real interval. The estimates allow the remaining partners to be composite. They do not supply the missing far-product inequality. [Ratliff's conditional criterion](https://doi.org/10.5281/zenodo.20288493) also separates a sieve calculation from a missing estimate on products of two primes. The cutoff, populations and coefficients are different.

## How to audit the result

* [ChenBridge](ChenBridge.lean) and [ChenCosts](ChenCosts.lean) prove the set inclusions, numerical thresholds, and implications for actual primes. [ChenGrid](ChenGrid.lean) verifies the exact integer sums for the mesh of denominator 896 with Lean's kernel.
* [ChenLocal](ChenLocal.lean) proves the exact survivor split, the parameter checks for the distribution theorem and a limiting argument for splitting the close products. [ChenProducts](ChenProducts.lean) checks the choice of factor, the affine interpolation inequality, the two derivative bounds and the directions of integer rounding.
* [ChenDecay](ChenDecay.lean) and [ChenRounding](ChenRounding.lean) prove the lower bound on the drop of the normalized sieve function from its defining properties. [ChenChambers](ChenChambers.lean) chooses one allowed branch valid over each open cube. [ChenCell](ChenCell.lean) proves the pointwise inequality including both integer roundings. [ChenSum](ChenSum.lean) recovers the exact loops as a finite sum. [ChenIntegral](ChenIntegral.lean) proves disjointness, integrability and the lower bound of $95991267495841142/2^{60}$ on the sum of the correction integrals. The transfer to the primes still needs a distribution theorem.
* [ChenLogs](ChenLogs.lean) evaluates the removal integrals. [ChenCoverage](ChenCoverage.lean) bounds the actual triple integral using a covering by triangles. [ChenTransfer](ChenTransfer.lean) shows precisely which extra hypotheses would transfer these results to prime counts.
* [ChenSieve](ChenSieve.lean) uses Mathlib's Selberg sieve. It proves how a collection of valid sieve weights, covering sets and distribution estimates implies the three bounds. The explicit premises `pricedLower` and `priced` specify what those certificates must satisfy. The file does not construct the infinite family of certificates.
* [QuarterCosts](QuarterCosts.lean) defines the triangles and checks their rational prices. The separate `trial8868` sensitivity experiment assumes all three original preprint credits. It plays no role in the 80.02% result.
* [Finite measurements](aggregate.csv) cover 21 doubling intervals. They do not establish the estimates for arbitrary sizes.

Replay the [independent distribution proof](close/README.md) with `bash calculator/close/replay.sh`. For the calculator replay, build the repository's dependencies and run `lake env bash calculator/replay.sh core`. The grid proof is the most memory-intensive step. It ran on a 31 GiB VM. To check the same sums without Lean, compile [chen_grid.cpp](chen_grid.cpp) with a C++17 compiler supporting 128-bit integers. The second and third columns of each output row give the initial cell count and numerator, the next two give their quotient counterparts, and the last gives the combined numerator. The common denominator is $2^{60}$.

```sh
c++ -std=c++17 -O2 calculator/chen_grid.cpp -o /tmp/twin-chen-grid
/tmp/twin-chen-grid
python3 -B calculator/aggregate_check.py | cmp - calculator/aggregate.csv
```
