# How many sums tell us the twin count?

Read the [one-page note](Scoring.pdf) or §4 of the [article](../../PrimeWindows-Research.pdf). Try the [offline calculator](../../calculator/TwinPrimes.html#moments). A prime p counts as a start when X < p ≤ 2X, even if p + 2 exceeds 2X.

## Can a score of zero force a twin pair?

In the [one-page sum](Scoring.pdf) the first matching line wins. [ShapeEquation.lean](ShapeEquation.lean) proves that the first line discards precisely the excluded neighbors, that the sum equals the hit count less the total deduction, and that the sum is strictly below the twin count for all sufficiently large X. The theorem `from_sum` still requires the sum to be nonnegative for arbitrarily large X.

The [fixed settings](../../calculator/TwinPrimes.html#momentQuartic) keep the same population for each comparison. The table reports sufficient rates rounded up, in points before deductions per pair kept. Each implication uses the trial rate on the same sufficiently large intervals.

| Cutoff | Uniform estimate | Using factor sizes | Trial rate | Implied lower bound in units of the predicted count |
| --- | ---: | ---: | ---: | ---: |
| Fifth root of 2X+2 | 6.852% | 3.71943% | 4% | > 0.00455 |
| (2X+2)^(100/401) | 5.56988 per million | 5.52836 per million | 6 per million | > 0.000000009409 |

[Seven binomial coefficients](ShapeMoment.lean) evaluate two sums over triples. [The reciprocal bound](ShapeSaving.lean) and [the estimate for three prime factors](ShapeWindows.lean) yield [a smaller ceiling including repeated factors](QuarticCost.lean). See [the exact test](ShapeSheet.lean), [rounding checks](ShapeFigures.lean) and [the two implications](ShapeEquation.lean). Neither trial rate is asserted to occur. The [moving cutoff](SlidePower.lean) needs a coefficient strictly above 0.05556.

## Which question is being answered?

| Question | Lean result |
| --- | --- |
| Can the same count be recovered by stopping at an even step? | [Centred error bound](LiftCentre.lean) and [recovery for real prime counts](LiftPlan.lean) |
| How many readings are needed at a trillion? | [Seven suffice](LiftSeven.lean). [Six can leave 0 and 1 indistinguishable](LiftHide.lean) in the integer table model with input error 1/20. |
| How close to optimal is this calculation in general? | [Within one reading](LiftMinimax.lean) for error 1/20 and known rate at most 1/5. Rounding a rate bound can widen the gap. |
| Can different tables produce identical exact sums? | [Yes for reciprocal integer rates](LiftExactSamples.lean) when the population ceiling is large enough. |
| Can we use the same sums to cancel different composites? | [Best linear combination of three scores](LiftOptimal.lean), [no loss](LiftSpread.lean), [rounded data](LiftNoisy.lean) and [strict gain for a fixed rate](LiftStrict.lean) |
| What can we say without measuring any sums? | [Chen's switching argument with marked factors](ChenSupply.lean) and [a lower bound for two adjacent factor counts](ChenFactorial.lean) for every fixed index |
| Can a negative score certify a twin? | [Upper bounds on the penalty](LiftWorksheet.lean) and a [minimum penalty](ChenFloor.lean) from one pair of columns. [Combine all overlapping pairs](ChenExponential.lean) to get a stronger [sufficient condition](ChenRule.lean) for arbitrarily late intervals. The starting point is unknown. |
| Can we use overlapping information from our readings? | [Recover lower bounds on groups of columns](ChenObservations.lean), [combine them without counting a partner twice](ChenGreedy.lean) and [sharpen both endpoints](ChenInterval.lean). [Three exact sums](ChenExample.lean) leave just one or two pairs possible. |
| Could a nonlinear operation on a fixed number of noisy readings settle the count? | [Indistinguishable integer tables starting from the actual counts](LiftAmbiguity.lean) with the same total and any fixed initial set of composite columns. [Quantitative ambiguity](ChenWidth.lean) reaches a constant multiple of the Hardy–Littlewood scale divided by log log X. |

The [rounding proof](ChenEnclosure.lean) places the full two-sum coefficient strictly between 0.019684675944 and 0.019684675945 at the paper rate. The [calculator recurrence](ChenRecursion.lean) works with rational partial sums. Equality with any partial sum is enough because the omitted terms are positive. [The one-score cutoff](ProfileCutoff.lean) is sharp in a model that preserves the real prime starts and all the fixed adjacent-count lower bounds. The changed labels in the counterexample need not be realized by p + 2.

[Keep the smaller prime factor](SiftMinimum.lean) of a two-factor neighbor. Write Y = 2X+2. A smaller factor above Y^(1/3) costs one point. A smaller factor in (Y^(1/10), Y^(1/3)] costs half a point. Smaller factors below or at Y^(1/10) cost nothing. [The weighted count](SiftTotal.lean) of twins plus these charges is at least 0.343248 M on every sufficiently large interval. [Two rational](ChenDifferenceCertificate.lean) [polynomial certificates](ChenOuterCertificate.lean) control the errors in the sieve integrals.

[Combine the group bounds](SiftThreshold.lean) with a [list of bounds on the difference](SiftFeed.lean). On the same intervals a bound on that difference gives a strict upper bound on all the two-factor misses. [The worked example](SiftWorksheet.lean) assumes the full-price group is at most 0.20 M and the difference at most 0.20 M/L. These inputs have no proof on arbitrarily late intervals. They illustrate the implication and how inclusive and strict bounds differ.

[Multiply the polynomial by 1 + t](PairedIdentity.lean). This makes the adjacent counts its coefficients. [The two bounds](PairedCrossover.lean) use the same two readings x and y. If x − y < 0.0858125 M, add (0.04290625 M − (x − y)/2) / L to the original lower bound. The [worksheet](PairedSelect.lean) accepts an upper bound on the difference for any fixed odd order. The difference and deficit bounds must hold together on the same arbitrarily late intervals. Neither has been established in the example in the paper. The [sharp cutoff](PairedFrontier.lean) includes the base requirement T + N₂ ≥ 0.343248 M. A zero drop is [impossible eventually](PairedPositive.lean).

Give every twin zero weight by subtracting F(a/(2L)) from F(a/L). The [remaining composite contributions](CompositeCount.lean) bound N₂ from above. Combine with Chen's estimate on T + N₂ for a [third test](CompositeRule.lean). At a = 1/2 the score in units of M/L [eventually exceeds 0.08696385701425](CompositeFloor.lean). An upper bound of 0.17277585701425 in the same units for arbitrarily late intervals would suffice. The [finite sums](CompositeSheet.lean) bound these constants without a numerical evaluation of exp.

[One table works simultaneously](MultiUniform.lean) for all the scales in any fixed closed interval bounded away from zero. For separate upper bounds on these composite differences, [one scale suffices](MultiExact.lean) to force any given count between 0 and q M, where q M is the base lower bound on primes or two-factor partners. Test [consistency](MultiFeasible.lean) first. [The calculator example](MultiExample.lean) checks three hypothetical inputs. All sharpness statements concern the label model. The altered labels need not be true prime factor counts.

What changes if I retain a score at each scale? A row specifies the order, scale, an upper bound on the negative of the score in units of M/L and optionally a positive drop cap in units of M. For any finite list, [the same one or two rows](CrossSelect.lean) give the full guarantee for every target y M/L. The proof gives [a simultaneous count table when a target cannot be forced](CrossExact.lean), including equality. [Both examples](CrossDigits.lean) compare two individually insufficient rows. They are tests of proposed estimates. We have no proof that the estimates hold on arbitrarily late prime intervals.

The observations are inputs. The [equivalence](LiftPlan.lean) leaves the sign on arbitrarily late intervals open. An alternative histogram of counts need not be realized by a prime interval. The score does not establish the twin prime conjecture.

## Subtract a signed charge

For each prime start p let n = p+2. Fix 1 ≤ D ≤ X^0.49. The [charge](MirrorCharges.lean) sums −μ(d) log(n/d) / log n over proper divisors d > D of n. A prime neighbor contributes zero. The [small-divisor model](MirrorSingle.lean) sums μ(d) log(n/d) / (φ(d) log n) over all odd d ≤ D for every p, including d that do not divide n. The difference approximates the count of twin pairs. The [uniform error theorem](MirrorUniform.lean) works for all cutoffs simultaneously, to any fixed inverse logarithmic precision relative to M. Separate [examples](MirrorExample.lean) check the signs and the correction for powers.

In the calculator, enter a lower bound on the model and an upper bound on the charge in units of M/(log X)^j. Both may be centered at the same value. The [worksheet](MirrorWorksheet.lean) requires a strict margin. The proof of a [percentage conversion](MirrorConvert.lean) for an average over cutoffs uses different inputs. The [stability result](MirrorBridge.lean) explains why changing D alone cannot supply a persistent surplus. Proving such a surplus on arbitrarily late intervals is open.

## Check the files

From the repository root, run the following commands.

```sh
node calculator/moments.cjs
python3 -B research/gap-two/replay.py --check-order
WITH_MOMENTS=1 bash calculator/close/replay.sh
python3 -B paper/citations.py
```

The second command checks the import order only. The third uses the [pinned analytic build](../../calculator/close/README.md) with Lean 4.33.0-rc1, checks the transitive imports in [modules.txt](modules.txt), then compares the cited theorem names and their axioms with [the recorded output](../../paper/citations-lift.txt). The article and appendix use this same list. None of these checks requires an interval sweep.
