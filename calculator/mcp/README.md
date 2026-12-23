# Twin-prime calculator for local agents

For E8, `twin_calculate` returns the proved count as `rows.E8.guaranteed` and the scenario as `rows.E8.conditional`. The legacy `trial` field is the scenario value. At a cutoff of one million the two counts are 3,509 and 5,596. The [standalone Lean proof](../recurrence/Certified.lean) establishes the former. The latter still requires the 34-mark prime estimate. The fields `extras.selection.unconditionalFloor` and `conditionalFloor` distinguish them even when a proposed list length changes.


For E9 the matching fields are <code>rows.E9.guaranteed</code> and <code>rows.E9.conditional</code>. They give upper bounds of 510*a* and 324*a* for a recurring gap divisible by 6*a*. With <code>scale = 7</code> the bounds are 3,570 and 2,268. The [first is proved](../recurrence/SixGrid.lean). The second uses the 34-mark estimate.

Call `twin_calculate` and inspect `extras.paperComparisons` to compare the paper's two conditional calculations for E20–E23. Each result has exact rational values, the remaining assumptions, a Lean file and a set of pins. Pass those pins to another call with the direct override `c` removed. This evaluates a scenario. It does not establish the missing inputs.

Request `twin_strategy` with `second: {}` to include both filters. The `combined.coverage` result reports the 22 individual signed lower bounds, strict cutoffs, decisive tests, and smallest sufficient subsets by inclusion. The `infinitude` object compares the rejection estimate with the scale-adjusted limit, separately from the fixed-window criterion in `twin_targets`. See [the mathematical scope](../surface.md). No server runs on the static website.

The same call returns `combined.chen`. The two strict targets come from the cutoffs for far and close products. `trialMargin` separately tests an unproved candidate-count estimate. See the [derivation](../chen.md). A positive trial margin does not change the joint optimum or certify a prime estimate.

This optional Model Context Protocol server speaks **stdio only**. A client starts it as a subprocess. It imports the same local data, rational arithmetic and inverse solver as the [calculator](https://mingusb.github.io/twin-primes/). The server starts no HTTP listener, fetches no papers and writes no files. The only code published by GitHub Pages is in [docs](../../docs/).

## Recover a count from weighted sums

For the one-or-four-factor test in Section 4.28, call `twin_moments` with `{"quarticA":"0.01","quarticPpm":"6"}`. The returned `quartic.targetPpm` is the sufficient rate per million survivors, including equality at its exact value. Omit the proposed rate to get just the target. Try `{"quarticA":"1","quarticPpm":"40000"}` for the fifth-root cutoff. For either fixed setting, `quartic.previousPpm` and `quartic.targetPpm` refer to the same survivors. The new target is the old value times `quartic.factor`, and `quartic.reduction` is the fractional decrease. See [the proof of both examples](../../research/gap-two/ShapeEquation.lean).

To move the cutoff use `{"quarticR":"1/4","quarticC":"0.0556"}` on its own. The hypothesis is H/R ≥ c/(ln X)^(2r) for arbitrarily large X, with 0 < r < 1/3 and c > 0.05556. The conclusion is T > b M/(ln X)^(3r) for any fixed b strictly below `quartic.limit`, on those sufficiently large intervals. Neither call verifies a hit rate or identifies a first valid X.

The signed divisor test uses `twin_moments` with, for example, `{"divisorFunds":"1","divisorBill":"0.99","divisorTarget":"0.0099","divisorPower":0}`. The first two fields give a lower bound on the small-divisor model and an upper bound on the signed charge. Both can be negative after subtracting a common baseline. The unit for both bounds and the target is M/(log X)^j, where j is `divisorPower`. Use the same intervals and the same dividing line 1 ≤ D ≤ X^0.49. The output `divisor.threshold` is exclusive. Proving the two input bounds together on arbitrarily late intervals with positive difference would imply infinitely many twin primes. See the [definitions](../../research/gap-two/MirrorSingle.lean) and [transfer theorem](../../research/gap-two/MirrorWorksheet.lean).

Use `twin_moments` with `{"X":"1e12","error":"0.05"}`. It returns `plan.minimum = 7`, `plan.ambiguous = 6` and no measured count. Supply the seven sums in order at r, r/2, …, r/64 to recover a count. The default rate is 1/(2 ln ln X). The error defaults to zero for API calls, so give it explicitly for rounded data.

A minimum applies to integer tables at the specified error, rate and population ceiling. When the proofs give only a range, read `plan.necessary` and `plan.sufficient` separately. A null upper limit means no guarantee was obtained at the requested precision in the supported orders. Use `order: "odd"` for the original sign criterion. For an algebra check, `{"X":"524288","order":3,"rate":"1/2","sums":["2049","129","9","1.5"]}` gives a fixed score of −31 and an adaptive lower bound of 1. The polynomial is a constructed example.

With `{"X":1024,"order":2,"rate":"1/2","sums":["68","243/8","971/64"]}`, the returned interval has endpoints 1 and 2. The field `observations.constraints` reports the additional information recovered from the readings. These sums also come from a constructed example. Use `lateOrder` for a fixed odd cancellation order and `deficit` for a proposed bound on the negative of the score in units of the predicted count divided by log log X. Use `lateTerms` for the number of overlapping pairs (default 10), and `lateScale` for a in r = a / ln ln X (default 1/2). Pass a strictly positive `lateDrop` to bound the difference between the two readings in units of M at order one. At higher fixed odd m it bounds the difference of the two order m − 1 scores divided by (2^m − 1) M. It must hold on the same intervals as the deficit bound. `{"deficit":"0.03","lateDrop":"0.04"}` gives `late.saving.exact` equal to `3/160` in units of M/L with default settings. `late.paired` is the allowance for the transformed score before deducting the difference. `late.threshold` takes the better result after that cost. The field `late.status` distinguishes `sufficient`, `refine` and `outside`. A proposed deficit equal to the partial sum is sufficient. The full coefficient is strictly larger. The proof of an upper limit needs 4a ≤ m + 2 + lateTerms. Otherwise `late.ceiling` is null. Changing a changes the premise to be proved. Set `factorIndex` to k to see the coefficient for partners with k + 1 or k + 2 factors. The separate **composite-only** bound takes `compositeDrop` in units of M/L with L = ln ln X. The input bounds L times (F(a/L) − F(a/(2L))) divided by M. The optional `compositeScale` defaults to 1/2 and `compositeTerms` to 11, using adjacent pairs with k from 1 through 12. Try `{"compositeDrop":"0.12"}` for a trial margin above 0.142159 M. A proposed upper bound at or below the proved floor has status `impossible` and a null margin. The status `refine-floor` means the rational comparison against the floor needs more terms. The `lateDrop` control instead uses M, so the same input is a different hypothesis. For a joint comparison pass `{"compositeBounds":["1/4 0.05","1/2 0.12","1 0.50"]}`. The two fields on each line are scale and upper bound in units of M/L. These inputs must all concern the same intervals. `compositeSweep` checks consistency first. If no line precludes consistency and the comparisons resolve, the largest individual lower bound gives the combined guarantee. A one-based line number identifies the best certified lower estimate. The field `winner` is true only when its ranking is proved by the rational enclosures. These inputs are illustrative. [The three-line example is checked in Lean](../../research/gap-two/MultiExample.lean). None of these asymptotic calculations affect a finite observation.

### Combine score bounds on the same intervals

Call `twin_moments` with `{"scoreBounds":["1 1/2 0.03 0.10","1 1/4 0.01 0.02"],"scoreTarget":"0"}`. Each line gives an odd order, scale, deficit and optional drop cap. The deficit and target multiply M/L. The drop cap multiplies M. Try `["1 1/2 0.03","3 1/2 0.00003"]` to use two orders without drop bounds. For these examples `scoreSweep.needsPair` is true. The proof of the two-row selection is in [CrossSelect](../../research/gap-two/CrossSelect.lean). The result is conditional on the inputs. An `outside` verdict means that some admissible count table can stay at or below the target. A `refine` verdict leaves the comparison open at the available precision.

## Setup

Use Node 20 or later. From the repository root run

```sh
npm ci --prefix calculator/mcp --ignore-scripts
npm test --prefix calculator/mcp
node calculator/mcp/client.mjs
```

To add the server to a local Codex installation run

```sh
codex mcp add twin_primes -- "$(command -v node)" "$PWD/calculator/mcp/server.mjs"
```

For other MCP clients choose the stdio transport, Node as the executable and the absolute path to `server.mjs` as the argument. A client that was already running during registration can use the included command-line client immediately. It calls the same seven tools through an MCP connection.

## What a reviewer can do

| Tool | Result |
|---|---|
| `twin_research` | Missing estimates, units, search terms and control ranges |
| `twin_bounds` | The 49 entries, typed links, cited sources and Lean files |
| `twin_strategy` | Minimum twin count for six simultaneous bounds, a matching example, tight constraints, strict cutoffs, E20 consistency and a shareable link |
| `twin_targets` | Simultaneous example, feasible ranges, minimum pin releases and exact thresholds |
| `twin_calculate` | Trial values, auxiliary quantities and optional counts for each sieve prefix |
| `twin_compare` | Differences from the paper settings for up to 32 scenarios per call |
| `twin_sweep` | Chart data for any of the 25 controls, with up to 512 points per call |

The fields `feasible` and `trialFits` concern only the rejection test. A null value with `precisionLimited` or `trialPrecisionLimited` means the certified logarithm enclosure cannot decide that arithmetic comparison. This differs from a conflict. Read the individual row `status` and `assumptions` for other calculations.

A true `feasible` flag means some choice of the free quantities satisfies the arithmetic. Use `trial.arithmeticFits` and `trial.issues` to evaluate the values actually entered. Both endpoints for the rejection coefficient are strict. The `conjecturalComparison` field reports a separate test based on the [predicted frequency of primes q and 3q − 2](../README.md). The solver never uses this unproved assumption to constrain the answer.

Use [the strategy guide](../strategy.md) to distinguish the two populations. In `twin_strategy`, try `{"bounds":{"f":"18/25"}}` to recover the initial conditional lower bound of 0.00091 forecast units. Use `{"model":"proposal","bounds":{"s":"0"}}` to see the effect of a tighter, unproved estimate for triples. The `allows-zero` outcome gives an explicit table of counts. A `positive` outcome identifies an implication. A `contradiction` flags conflict with the cumulative twin bound. Every result carries `proved: false`.

Use `second: {}` on `twin_strategy` to include the stricter filter on the same interval. The `combined` property gives joint and individual minima, transfer amounts, a common witness, and a sensitivity table for five integration resolutions. E20 applies to the shared twin count. The `n` cap belongs to the first filter and is always shared. [The combined derivation](../strategy.md#combining-two-filters) describes the remaining assumptions.

Each calculation is independent. A scenario contains a `method`, a `pins` object and an `inputs` object. Use strings for decimal pins to preserve every digit. The symbols `a`, `l` and `c` correspond to E20, E21 and E22. For the window test, `m` is the integer multiplier and `r` bounds rejections through my divided by H(y). For the direct test, omit `m` and interpret `r` as the bound through x divided by H(x). A pin overrides the corresponding slider. Consult [the derivation](../README.md) before substituting a bound from a paper.

```sh
node calculator/mcp/client.mjs twin_research
node calculator/mcp/client.mjs twin_strategy '{"bounds":{"f":"0.72"}}'
node calculator/mcp/client.mjs twin_strategy '{"bounds":{"f":"0.79"},"second":{}}'
node calculator/mcp/client.mjs twin_strategy '{"bounds":{"f":"0.8"},"second":{"h":"0.707911174","d":"0.307181752"}}'
node calculator/mcp/client.mjs twin_bounds '{"ids":["E21","E22","I15"],"details":true}'
node calculator/mcp/client.mjs twin_targets '{"pins":{"m":10,"r":"0.40"}}'
node calculator/mcp/client.mjs twin_targets '{"method":"direct","pins":{"l":"1.2759"}}'
node calculator/mcp/client.mjs twin_calculate '{"inputs":{"stages":5},"ids":["I13","I21"],"includePrefixes":true}'
node calculator/mcp/client.mjs twin_compare '{"scenarios":[{"pins":{"a":"3.2290","l":"1.238"}},{"pins":{"a":"3.203","l":"1.2759"}}]}'
node calculator/mcp/client.mjs twin_sweep '{"axis":"stages","ids":["I13","I20"]}'
```

A returned link encodes the proposed inputs in the URL fragment. Review it before sharing any unpublished values. The server makes no claim about the correctness of a paper or the truth of a proposed estimate. Before applying a source, compare its population, cutoff, normalization, inequality direction and hypotheses with the [Lean statement](../Export.lean).
