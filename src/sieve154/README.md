# From a 156-wide tuple to a test for 154

**Current status.** The bound of 156 here uses [Song and Yue, §3.1093–§3.1118](https://hexagonmath.org/pdf/2612.03065#page=248) as an external analytic input. No result below lowers it to 154. The endpoint subtraction builds on [Allahyar and Yianni, Proposition 2.2](https://hexagonmath.org/pdf/2612.00427v2#page=2). See [the paper, pp. 2–3](../../PrimeWindows-Research.pdf) and the [technical appendix](../../PrimeWindows-Appendix.pdf).

## Replication

Use Python 3.11 or later with NumPy, Poppler's pdftotext and a C++17 compiler on Linux. Run from the repository root. The input must be the 14 December 2026 PDF stamped v2. Both the unversioned and v1 URLs served the same bytes during this study. The reader checks SHA-256 before extracting any table. No external publication is bundled.

```sh
curl --fail --location https://hexagonmath.org/pdf/2612.03065 -o song-yue.pdf
python3 -B sieve154/tables.py song-yue.pdf
python3 -B gap_margin.py
OPENBLAS_NUM_THREADS=1 python3 -B sieve154/physical.py song-yue.pdf
```

The [exact margin calculation](../evidence/gap_margin.json) uses rationals, integer square roots, a finite exponential sum and a lower logarithm test. The table reader checks two 98-dimensional positive definite matrices by exact fraction-free elimination, coefficient tables, 889 prices, ten interval charges, discarded mass bounds and the two groups of 126 indexed error rows. These checks establish the implications of the printed data. They do not certify the analytical estimates used to obtain those data. The 18.706 ppm calculation is explicitly a sensitivity analysis.

## Dimensions and interpretation

Every start in each band is evaluated. The [three runs](../evidence/gap_mappings.json) use long doubles. Floating-point evaluations are not interval enclosures. The last few digits may depend on the platform. For each start n the program evaluates the quadratic form of Definition 3.1097 with all 34 sites and all 98 components. With x between 10 million and 40 million the preliminary modulus equals one. Each term is periodic before the smooth cutoff. We tabulate every residue, summing all allowed squarefree roots exactly once by partitioning them among distinct sites. The largest period is 30,030. The relative bump is exp(−1/(1−u²)) on |u|<1, with u=(2n/x−3)/0.98. Its normalization cancels.

* **Test bank.** All seven sieve files and five fact registries contribute parameters. Generate the first 10,000 primes locally. Combine duplicate divisor parameters and duplicate bases. The tiers apply trial factors through 29, then the registered factors with d³ ≤ m, base 2, base 3 and finally the union of 10,028 Fermat bases. All checks preserve primes in this range. Additional observations in the registries are catalogued, not treated as new independent estimates. A separate Eratosthenes sieve counts false positives and genuine consecutive pairs. Once a number is proved prime, Fermat's little theorem licenses skipping its remaining modular powers.
* **Interior calculation.** For the last three tiers, sort positive interior counts by weight divided by count. The first entry exceeding the residual budget determines the cutoff. This minimizes the displayed piecewise linear upper bound. Starts with zero accepted interior values pay their whole weight. The independent all-prime reference checks the resulting upper bound. In the last tier no composites remain, so the isolated weight equals the exact measured charge.
* **Count calculation.** The count cap uses every prime start as support, and the measured number of gaps ≤156 minus twins as budget. Prime-start support is valid because consecutive endpoints require a prime start. The statistic named signed excess uses the signed quadratic minorant. It differs from the full score and is negative in these small bands. The large-scale proof concerns a limit.
* **Why the windows differ from the limit.** When the preliminary progression excludes all factors through 13 at all marked sites, the 123 missing positions are automatically composite. That preliminary restriction is absent at these sizes.

## What composes in Lean

[GapNetwork](../GapNetwork.lean) minimizes competing bounds on the same quantity. [GapScore](../GapScore.lean) proves an identity if all sufficiently late gaps exceed 154. [GapBand](../GapBand.lean) prices errors locally. [GapLimit](../GapLimit.lean) proves that substituting banks containing the base-2 test leaves the limit unchanged under its explicit pointwise growth hypothesis. [GapFactors](../GapFactors.lean) supplies a uniform estimate used to check the scale of that hypothesis. These results do not infer a uniform bound on the frequency of two endpoints from individual primality-test error rates.

## What the table contributes to 154

Run `python3 -B sieve154/joint.py song-yue.pdf` with SciPy installed to reproduce [the comparison](../evidence/gap_joint.json). Add `--cache DIRECTORY` to retain the candidate starts and reference counts. The experiment measures a finite weighted cost. It uses the same 70 million translations as the earlier run. It does not import any limiting estimate at a small cutoff.

* A start whose two endpoints pass the screen has a weight, a count of interior hits, and a count of hits still available after reserving one error per false apparent twin. [GapReserve](../GapReserve.lean) proves the reservation. [ScreenCredit](../ScreenCredit.lean) deals with the overlap when another test is added.
* The linear program chooses nonnegative prices for a gap, an interior error, and an error outside the reservation. All starts are then re-evaluated at those prices. Three cases use the total error count, the additional reciprocal sum of false twins, or the number of false twins. The other three use the same information together with the exact count of gaps of 156. This last count is an input to those three comparisons. It is measured by an independent Eratosthenes sieve.
* [GapRelay](../GapRelay.lean) combines the table and the signed gap criterion. [GapNoTwin](../GapNoTwin.lean) observes that if every sufficiently late gap exceeds 154, all apparent late twins are false. [GapTransfer64](../GapTransfer64.lean) identifies the error that the improved finite estimate changes. It cannot by itself change the bound on a gap that recurs infinitely often.

## Signed score and two choices of weights

Run `python3 -B sieve154/patch.py song-yue.pdf` from the repository root with the same pinned input. This verifies both sets of positive pivots with integers and recomputes the total charges as exact fractions. [GapReweight](../GapReweight.lean) proves the resulting comparison given the analytic estimates. The tool produces [gap_patch.json](../evidence/gap_patch.json).

Run `python3 -B sieve154/minimum.py song-yue.pdf` to reproduce [the three finite comparisons](../evidence/gap_minimum.json). This is the signed score stage. Its numerator is different from the unsigned total used in the screening experiment. [GapMinimum](../GapMinimum.lean) proves the pointwise comparison for every interval. The table of rounded observations provides no uniform bound on later intervals.

## What would have to recur if 154 failed?

[GapStair](../GapStair.lean) proves six nested lower bounds using [Song and Yue's 34-mark theorem](https://hexagonmath.org/pdf/2612.03065#page=248) as the explicit input. [GapSpectrum](../GapSpectrum.lean) proves the simultaneous elimination rule. When all late gaps are at least 156, two primes less than 312 apart must be consecutive. The test computes which recurring sizes could explain every set of marks. It makes no prediction about which gaps actually recur.

* Run `python3 -B sieve154/spectrum.py` to read the exact [five](../GapFive.lean) and [six](../GapSix.lean) certificates and recompute the [table](../evidence/gap_spectrum.json). A returned six-element set is evidence that these rows alone cannot force seven sizes. The optional flag `--suppose-absent 162` explores an extra assumption. Every exclusion needs a proof for [GapCascade](../GapCascade.lean).
* With [PySAT](https://github.com/pysathq/pysat) installed (`python-sat==1.9.dev27` in this run), `python3 -B sieve154/search_spectrum.py --lean` searches for a new pattern that contradicts the first surviving example. The standalone output imports GapSpectrum and needs a Lean check. A solver failure cannot justify a new bound.
* [GapShared](../GapShared.lean) proves that the tests share a single allowance for accepted interior composites and a single count of starts. [GapMany](../GapMany.lean) proves the resulting sufficient inequality for a gap of at most 154 after a given cutoff. A uniform estimate is still missing.

## Starting remainders and a smaller quadratic loss

[GapLocalScore](../GapLocalScore.lean) specifies the analytic assumption in [Song and Yue, Definitions 3.1092 and 3.1093, Lemma 3.1115](https://hexagonmath.org/pdf/2612.03065#page=239). The test function can be fixed with support inside (1, 1 + 1/m) before taking the limit. A residue can be chosen at each primorial. The conclusion DHL(34, 2) alone would be insufficient. [GapResidue](../GapResidue.lean) lifts the prescribed remainder. [GapFour](../GapFour.lean) verifies four sets of positions and proves coverage for every prime p ≥ 73. [GapClasses](../GapClasses.lean) derives the consequence for each class. [GapAllClasses](../GapAllClasses.lean) requires them all simultaneously. [GapClassBudget](../GapClassBudget.lean) and [GapClassMass](../GapClassMass.lean) price actual starts using shared bounds and local weights.

Run `python3 -B sieve154/projection.py song-yue.pdf` to compare [the new receipt](../evidence/gap_projection.json). The script compares all 889 nonzero entries with [GapPriceTable](../GapPriceTable.lean) and inserts the zero at 3190. [GapPriceLines](../GapPriceLines.lean) extends the endpoint check to the entire interval. [GapProjection](../GapProjection.lean) uses the vanishing inner function. [GapDeletion](../GapDeletion.lean) charges each length 33 times, once for each of the other possible omissions. [GapTotals](../GapTotals.lean) retains all three 25 percent safety factors. The resulting [sufficient inequality](../GapProjectedScore.lean) allows a net cost of 12.4261 millionths. It still requires a bound at arbitrarily large scales for the same weights.

## Every block of 78 even numbers

Run `python3 -B sieve154/blocks.py` from the root to reproduce [the fixed-cutoff comparison](../evidence/gap_blocks.json). Supply `--prime 79 --through 208 1000 1000000` to vary both parameters. The script checks the 17 actual [patterns](../GapCoverRows.lean) and their exceptional residues. The proof in [GapCover](../GapCover.lean) checks that no even starting distance can meet every exception list. [GapNarrow](../GapNarrow.lean) checks why an admissible 34-mark pattern itself cannot fit inside a span of 154.

Under LocalScores and the hypothesis that gaps through 154 eventually stop, [GapIntervals](../GapIntervals.lean) gives six sizes through 208 plus another size for each further full block of 78 even numbers. [GapJoint](../GapJoint.lean) also counts the separate start classes for 156, crediting size 156 only once. Every cutoff is fixed before the interval moves out. An earlier seed in the finite profile can also be passed to the generic extension theorem.

[GapJointScore](../GapJointScore.lean) feeds that count into the test for 154. An upper estimate for all nearby starts through a million must increase by less than 6,408 over its value through 208 before the new subtraction makes this comparison sharper. No such saving is asserted. The analytic estimate remains an input.

## What the 156 pairs must contribute

Run `python3 -B sieve154/cross.py song-yue.pdf` with the same PDF as above. The program reads the seven nonzero border entries, checks both positive forms, verifies the transcription in [GapEndpointPrice](../GapEndpointPrice.lean), and computes the endpoint thresholds in [the receipt](../evidence/gap_endpoint.json) using rational numbers throughout.

If 154 fails, consecutive endpoints must account for the surplus of the signed prime sum over the ordinary mass. On the original weights, bounding a single unrestricted square and keeping the cross terms raises the necessary contribution from 0.5256317 to 6.2278165 millionths on the common scale. With the proposed changes the corresponding bounds are 2.7508576 and 11.714549. These are weighted sums, not frequencies. [GapEndpoint154](../GapEndpoint154.lean) would give 154 from a matching upper estimate on arbitrarily late intervals. We have no such estimate. [GapExactScope](../GapExactScope.lean) quantifies the slack that a broader estimate must remove.

[GapUnmasked](../GapUnmasked.lean) translates the same estimate for up to 34 hits into a frequency criterion. [GapPresieveDensity](../GapPresieveDensity.lean), [GapFolded](../GapFolded.lean), and [GapPacket](../GapPacket.lean) give the normalization, local cancellation and pointwise bound. The paper lists the remaining analytic assumptions, including sampling and approximation of the outer profile.

## Three sizes per block and a common count

Run `python3 -B sieve154/mesh.py` and compare with [the receipt](../evidence/gap_mesh.json). The independent calculation reads the masks, prime residues, shifts and 21 groups in the Lean files. It visits every unordered pair of candidate indices in each group and every combination of the three remaining residues. The Lean proof uses intersection of the masks missed by the first index. Both methods rule out a choice of just two gap sizes.

* [GapBlockCount](../GapBlockCount.lean) applies in every fixed block of 105 even sizes starting at 44 modulo 210. Under [LocalScores](../GapLocalScore.lean) and failure of a recurring gap of at most 154, three sizes must occur together in each sufficiently late fixed relative interval.
* [GapTagSum](../GapTagSum.lean) combines residue choices for each of 20 admissible patterns. Their labels modulo 30,030 are disjoint. Try `--extend 17 19 23 29 31 37` to vary the additional primes, or `--through 252 461 462 1000000` to change the diameter. All these choices are fixed before taking a limit. The threshold need not be uniform.
* [GapAssembly](../GapAssembly.lean) combines the two counts, deducting one possible overlap. Use the resulting label count in [GapLedger154](../GapLedger154.lean). Competing bounds on the same labels take a maximum. Even large fixed counts can be negligible relative to a sum growing with the interval.
* [GapTraceCost](../GapTraceCost.lean) and [GapTraceFamily](../GapTraceFamily.lean) give necessary costs of one approach to pair estimates. The test adapts [section 8 of the 6 November preprint](https://hexagonmath.org/pdf/2610.00419v2#page=18) to the full profile in [Song and Yue, definitions 3.953–60](https://hexagonmath.org/pdf/2612.03065#page=211). It concerns auxiliary squares with the stated trace, support, measures and symmetry. The estimate says nothing about the actual number of prime pairs or the validity of the original preprint's applications.

## Splitting the two error sources

Use `python3 -B sieve154/slices.py song-yue.pdf` to reproduce [the split receipt](../evidence/gap_slices.json). Apply Cauchy–Schwarz separately to failures of Definition 3.971 and to the remaining failures of Definition 3.973. The nonnegative mass estimates in Table A.4 bound the second group even when the groups originally overlap. [GapPartition](../GapPartition.lean) proves the finite split and compares it with pooling. [GapSplitScore](../GapSplitScore.lean) and [GapSplit154](../GapSplit154.lean) raise the proposed score and pair allowances to 12.74917 and 12.019079 millionths. The latter also applies the count of 16,121 starts if the required bound on paid pairs is proved. [GapFlexible154](../GapFlexible154.lean) allows any proved score excess up to 1. [GapLossEnvelope](../GapLossEnvelope.lean) reuses the revised weight and accepts two new rows of estimates on the same limiting moments. The analytic inputs, including the required upper bound on consecutive pairs, remain explicit.

## Interpolating the two functions together

Use `python3 -B sieve154/knots.py song-yue.pdf` to reproduce [the calculation](../evidence/gap_knots.json). The optional `--write` regenerates [GapKnotTable](../GapKnotTable.lean). It checks each row of Tables A.3 and A.6, including both one-sided values at the last inner knot. On the part reached by Definition 3.971, compare the two values before maximizing the size of their difference. On projections, use the disjoint supports and the actual coordinate heights. [GapKnotBridge](../GapKnotBridge.lean) states the comparisons and [GapKnotSums](../GapKnotSums.lean) applies them to the squared sums of Lemma 3.981. [GapKnotFlow](../GapKnotFlow.lean) passes the resulting estimates to [GapKnotTarget](../GapKnotTarget.lean). With the stated inputs the score allowance becomes 14.52609 parts per million and the separate single-square allowance becomes 13.69423 millionths. Neither supplies the missing estimate on pairs.

For a comparison with the original matrix, [GapOriginalLedger](../GapOriginalLedger.lean) uses exactly the same three improved bounds with the original price coefficients. On these inputs the original matrix retains more than 99% of the gain relative to 6.605 ppm. This comparison uses lower bounds on the score, not changes in observed scores.

## Prime differences with restricted factors

Run `python3 -B sieve154/friable.py --check` from the root. This checks all 6,732 differences, divisibility and missing residue certificates for twelve lists of 34 positions, as well as the deletion comparison with [Ju, Theorem 1.6](https://hexagonmath.org/pdf/2612.00999v2#page=9). The inference in GapSmoothPairs takes the 34-position result of [Song and Yue, Theorem 3.1116](https://hexagonmath.org/pdf/2612.03065#page=248) as a premise. The conclusion concerns some fixed recurring difference. The two primes need not be consecutive under that premise alone.

To reproduce the five displayed diameters with GNU C++ and libstdc++ on Linux, run

```bash
g++ -std=c++17 -O3 -march=native sieve154/smooth_search.cpp -o /tmp/smooth_search
/tmp/smooth_search 31 6 34 36 0 3600 50000 1
/tmp/smooth_search 37 2 34 40 0 4319 24000 32
/tmp/smooth_search 41 2 34 34 0 1198 60000 3817 5
/tmp/smooth_search 43 2 34 34 0 495 1000000 43
/tmp/smooth_search 47 2 34 34 0 495 1000000 47
```

Each line contains the cutoff, cardinality, diameter and positions. Take the last line for cardinality 34. Multiple patterns can give the same diameter. The search uses bounded branching with a seed. No assertion of minimality follows from that search. The certificates themselves are in GapFriable31, GapFriable47, GapFriable73 and GapFortyOne. The optional final argument branches on omitted residues through the indicated prime before the search. Each branch has its own visit budget.

Run `python3 -B sieve154/page_one.py --check` to check the page-one row order and proof references and repeat the joint calculations against evidence/page_one.json. The minimum for all 39 distinct requirements is six. This combines the 24 distinct earlier lists, twelve restricted-factor lists and the three deletions in GapSmoothTriangle. The original six-element example no longer works. The new one needs 180 instead of relying on 156 and 162 for all of the deletions. The measured savings from finite counts cannot certify an asymptotic price in GapSystem154.

## Same interval and changed loss estimates

[GapBandPrice](../GapBandPrice.lean) uses the ending residues of prime gaps above 156 to improve the starting counts. The same input bounds imply at least 249,955 longer gaps through one million, plus 1,836 starting residues of 156 modulo the product of the primes through 31. Adding 73 to that modulus yields 75,276 starting residues. These gains apply on sufficiently late intervals under LocalScores and the assumption that short gaps cease. They imply no fixed improvement in a limiting density.

Use `python3 -B sieve154/renewal.py song-yue.pdf --check` to check the 13-by-16 integral budget and its rounded powers against the [pinned source](https://hexagonmath.org/pdf/2612.03065) and [recorded results](../evidence/gap_renewal.json). The code uses integer arithmetic on the rounded cells and powers. [GapLowTransfer](../GapLowTransfer.lean) proves the step from the stated per-coordinate integral hypotheses to the offered loss ceilings. [GapRenewalBudget](../GapRenewalBudget.lean) tests both weights against those ceilings. The limit identification and loss estimates needed to apply this to the actual sieve are premises, as is any upper estimate on the required square.

## From arbitrary lists to counts in a single interval

Run `python3 -B sieve154/extract.py --check` to regenerate the selection proof in memory. The search compares single steps with simultaneous deletions from [Ahmad, Lemma 4](https://hexagonmath.org/pdf/2612.03963v1#page=2). [GapOmit](../GapOmit.lean) and [GapSelect](../GapSelect.lean) prove the inference rules for arbitrary input sets. [GapExtract34](../GapExtract34.lean) checks all branches. The search finds sufficient thresholds and does not optimize over every possible argument.

For ordinary prime differences [GapDelta](../GapDelta.lean) uses DHL 34. [GapPreceded](../GapPreceded.lean) uses the stronger progression estimate for consecutive gaps after long gaps. [GapLocale](../GapLocale.lean) does the finite selections at a common starting point before any counts are combined. [GapIsolation](../GapIsolation.lean) deducts 5,555 starting primes at the million cutoff and takes the better applicable cap. Rebuild the page-one report when either count or the block calculation changes.

## Distinct gap labels

For a pair p < q of consecutive primes, the new label records the block of the gap (158 to 312, 314 to 468, and so on) and the residue of q minus the block's right endpoint modulo 73 × 31#. The modulus is fixed throughout. Subdividing the interval cannot create labels. Run `python3 -B sieve154/page_one.py --check` to reproduce the 44 clusters and recompute the count using [right_blocks.py](right_blocks.py). This verifies 191,760 possible translations and a lower bound of 3,084 blocks per translation.

[GapBlockLabels](../GapBlockLabels.lean) and [GapMatched](../GapMatched.lean) require the progression result of Song and Yue plus eventual absence of gaps through 154. [GapMissing](../GapMissing.lean) states exactly what kind of missing label would suffice to get a contradiction. A numerical experiment at finitely many cutoffs does not meet that condition. [GapRightFlow](../GapRightFlow.lean) propagates the improved counts to both sides of the prime-start calculation and keeps the stronger of the resulting bounds.

## Revised scores and double-hit mass

Run `python3 -B sieve154/closure.py song-yue.pdf --check` to reconstruct the 252 signed terms, error allowances, both sets of low moments, four 98 by 98 rational tests and three four-coordinate comparisons. The inputs are the pinned Song–Yue v2 tables. The proof in the separate appendix on pages BL–BS explains which analytic statements are used. The separate test `python3 -B sieve154/page_one.py --check` propagates those prices and recomputes the scores, loss share and obstruction ratio.

[GapBorder](../GapBorder.lean) uses the published comparison for arbitrary discarded coordinates to prove the three inequalities for the modified weight. [GapResolved](../GapResolved.lean) links the double-hit bound to the common endpoint test. The lower bound of 24.559608 millionths is necessary if every sufficiently late gap exceeds 154. It is an absolute weighted sum, with the same averaging factor as the prime sum. The separate upper estimate tested here still costs more than 224 times that allowance.

## Prime-product regions

Run `python3 -B sieve154/regions.py` to compare the exact rational triangulation with [RegionData](../RegionData.lean). The Python program emits a table of vertices and cell indices with `--emit`. [RegionCheck](../RegionCheck.lean) independently recomputes the wall tests, order of the faces, determinants and rounded contributions. Appendix BT–CA gives the geometry, convexity argument and required analytic estimates. The page-one calculation feeds these savings into the partner counts, the upper bound on twin primes and the test on rejections. These are unweighted counts and supply no new estimate for the weighted pair separated by 156.

## Excluding nearby unmarked primes

The proof from [GapGuard](../GapGuard.lean) through [GapGuardWidth](../GapGuardWidth.lean) gives a finite bound uniform in the extra offset. [GapFrequentRows](../GapFrequentRows.lean) uses the sample hypotheses to obtain a quantitative preceding gap. [GapFlankJoint](../GapFlankJoint.lean) applies the original price, the count from the combined table and the new spacing price to the same restricted square. The comparison uses the approximating square only for the error calculation. Run `python3 -B sieve154/page_one.py --check` to check the row map and the rational rounding margin after all three losses. The analytic input remains as described in Appendix CC–CH.


## The upper bound on all 34 rough marks

[GapGuardClear](../GapGuardClear.lean) excludes 34 residues for each prime greater than 156 inside a fixed start class. [GapMarkedJoint](../GapMarkedJoint.lean) applies the minimum of the resulting count, the former spacing bound, and the available start counts directly to the restricted square. See I13 in the paper and CI in the technical appendix. Multiplication by a worst-case weight per start can still cancel the logarithmic gain.
