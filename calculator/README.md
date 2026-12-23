# Replaying the calculator

### The one-page equation

Open the [score panel](TwinPrimes.html#momentQuartic). Choose **Moving cutoff** to reproduce the [one-page equation](../research/gap-two/Scoring.pdf). The displayed sum uses the first matching line for each prime, so a discarded pair never earns a point. **Four percent** and **Six hits** select the two fixed cutoffs from Section 4.28. **Five hits** falls short with the same cutoff as **Six hits**. **Find target** removes the trial rate.

For a fixed cutoff the panel compares the sufficient rate before and after accounting for the sizes of the prime factors. Comparisons use exact fractions. The displayed sufficient rates round upward. These inputs refer to arbitrarily large intervals. The [Lean proof](../research/gap-two/ShapeEquation.lean) does not establish that the sum reaches zero on those intervals.

### Recovering the twin count

In the [weighted sums panel](TwinPrimes.html#moments), auto mode uses the first certified midpoint error below one half at the requested precision, when available. It checks both odd and even orders. The panel compares this upper limit with an explicit pair of indistinguishable count tables when one is available. The conditional comparison with sieve bounds uses the last available odd step. [Proof index](../research/gap-two/README.md).

In the three-sum example, the calculator deduces that at least 112 partners have two or three factors. Applying this information changes the possible twin counts from an interval that includes zero to exactly one or two. These are constructed sums. [Both possibilities are attained](../research/gap-two/ChenExample.lean). A separate test asks whether a trial bound on the score, if proved on arbitrarily late intervals, would suffice for the conjecture. For the paper rate, step one and ten overlapping bounds, try 0.019684675944 and 0.019684675945. The lower value suffices. The larger can admit a zero-twin table in the single-score model. Click **Try two bounds together** for a deficit of 0.03 M/L and an upper bound of 0.04 M on the difference x − y. This bound gives extra credit of 0.02290625 M/L. The two trial bounds would need to be proved on the same arbitrarily late intervals. The comparison is [sharp for the two bounds](../research/gap-two/PairedFrontier.lean). The drop is strictly positive on sufficiently late intervals.

**Which two-factor misses matter?** Each input is a proposed bound on the same arbitrarily large intervals. Write Y = 2X+2. The calculator deducts a full point when the smaller factor exceeds Y^(1/3), half a point when it is in (Y^(1/10), Y^(1/3)], and zero otherwise. The total field bounds the size of the two charged groups together. The discount field lower-bounds the excluded group plus half the half-price group. These four values are in units of M. The drop rows use M/L. **Combine a group and a drop** reproduces the [strict inequality in Lean](../research/gap-two/SiftWorksheet.lean). Use **Copy drop rows from below** only for estimates on those same intervals. The [exact cutoff](../research/gap-two/SiftThreshold.lean) concerns the real counts after reducing the drop rows to one strict bound on all two-factor misses.

The second panel keeps only F(a/L) − F(a/(2L)). Its trial input uses M/L, where L = ln ln X. Twins have weight zero. At the paper rate try 0.078 (impossible eventually), 0.12 (sufficient if proved), and 0.173 (too large for the stated test). See [the lower limit](../research/gap-two/CompositeFloor.lean) and [the resulting bound on twins](../research/gap-two/CompositeRule.lean). **Compare three trial bounds** checks several scales together and ranks the estimates when the joint assumptions are consistent. In the count model the [best single upper bound](../research/gap-two/MultiExact.lean) gives the joint guarantee for this type of input. The [example](../research/gap-two/MultiExample.lean) has a separate Lean proof. These controls never apply an eventual inequality to the displayed X.

Run `node calculator/moments.cjs` to check the rational arithmetic, the counterexample with identical observations, the three-sum example, the threshold test and the strict improvement from adaptive cancellation.

### Distinct gap sizes (E8)

The worksheet reports two lower bounds at the chosen cutoff. **Proved** uses the 50-mark theorem. **With estimate** uses the weighted 34-shift estimate and, for list lengths below 181, also needs a new selection theorem. At one million the respective counts are 3,509 and 5,596. The proof of the first is [self-contained apart from its pinned libraries](recurrence/README.md). The [limit of a 50-mark incidence argument](ResidueBarrier.lean) is distinct from an upper bound on the primes.


### Prescribed divisors (E9)

For the chosen positive integer *a*, [the 50-mark proof](recurrence/SixGrid.lean) guarantees a gap divisible by 6*a* through 510*a* immediately after arbitrarily long gaps. The limit 324*a* uses [a separate 34-mark estimate](WindowSurplus.lean). Changing the multiplier updates both limits. The trial list length affects E8 only.

[Project overview](../PROJECT_GUIDE.md) · [Build and verification](../REPRODUCE.md) · [Current proof status](../paper/CLAIMS.md)

In the first panel, compare E20–E23 using either set of estimates from the paper. Each button sets two inputs and releases the direct override on the third. The other pins remain in place. The figures are implications. See the [two sets of assumptions](../paper/CLAIMS.md#e21) before using them. Older experiments below keep their original parameters so that comparisons can be reproduced.

[Two comparisons with Chen primes](aggregate.md) · [Which estimates remain open?](chen.md) · [Finite measurements](aggregate.csv)

[All 23 tests](surface.md) · [Inspect every filter inequality](Surface.lean) · [Scale reduction](JointReach.lean) · [Reproduce the sweep](enumerate.cjs)

Open **Inspect all 23 tests** to see when the proposed inputs would force a positive count. There are 22 inequalities for the two populations and one rejection criterion for infinitude. Each displayed bound is conditional. The full count table has a zero-twin example without a further estimate limiting composite partners.

Open [the static entry point](../docs/index.html) in a browser after cloning. The same files can be served from the repository's `docs/` directory. There are no package downloads, network calls or accounts needed for the calculations. External source links go to GitHub and the papers.

## Where should we search?

The [strategy guide](strategy.md) describes six simultaneous estimates for one filtered set of partners. The worksheet minimizes the number of twin pairs compatible with those estimates and displays an example attaining that minimum. It exposes the exact missing inequality for each of three approaches. The model draws a distinction between a feasible zero, a positive conditional margin and incompatible hypotheses. Choose **Combine two filters** and **Load 79% example** for a case in which neither group of bounds alone gives a positive minimum. **Load 80% example** shows how the cost of three-factor partners changes a trial. A separate [historical comparison](history.md) varies two inputs to the original rejection test.

## What would suffice for infinitely many twins?

The [worksheet](../docs/index.html) shows all 49 rows and 25 controls. Enter a value to pin it, or press the padlock to hold its current value. The middle column keeps your trial. The last column shows one simultaneous example. **Allowable ranges** distinguishes two questions. Which values work if all other unpinned estimates may change? Which values work if every other entry stays at the example? Independent choices from the first set of ranges can be incompatible.

Use **Try R = 0.40** to see the effect of one pin. The window moves from 10 to 11 under the initial coefficients. Pinning 10 as well keeps the multiplier fixed and raises the requested candidate floors. Adding incompatible pins shows minimal sets you could release. **Pin targets** adopts an example as a new trial. A shared link records the active scenario in the URL fragment. A separate [local MCP interface](mcp/README.md) lets a research agent run the same tests.

Let $T(x)$ count twin starts through $x$, $L(x)$ count prime starts for which the partner has at most two prime factors with multiplicity, and $A(x)$ retain the partners $uq$ with $q$ prime, $u$ either 1 or prime, and $u^4\le q^3$. Test the retained partners at bases 2 and 3. Let $R_0$ count rejections and $E$ count composites that pass both tests. The [counting identity](../src/PartnerCredit.lean) is $T=A-R_0-E$. Normalize by the Hardy–Littlewood forecast $H(x)$.

* E20 is an upper limit $a$ on $T/H$. E21 and E22 supply eventual lower bounds $l$ and $c$ on $L/H$ and $A/H$. The worksheet uses a Lean enclosure $D_-<K\log(4/3)<D_+$ of width $10^{-30}$. It requires $0<c\le l-D_+$ for this deduction. A stronger independent proof of E22 might bypass this particular restriction.
* **Window** uses $x=my$ for a fixed integer $m\ge 2$. The calculator explores $m=2,\ldots,16$. If $R_0(my)\le r H(y)$ along an unbounded sequence and $r<mc-a$, the [limiting comparison](LateThreshold.lean) forces a twin in $(y,my]$ on all sufficiently late members of that sequence. The [finite comparison](Export.lean) uses $m\le16$ and the weaker forecast inequality with $(1024/1025)^2$. The worksheet uses the limit.
* **Infinitude at scale $m$** needs only $r<mc$ at any fixed positive integer multiplier. [JointReach.lean](JointReach.lean) reduces this condition to the direct test. The upper bound must apply at arbitrarily large cutoffs in the same units. Requiring a pair within the current window is a separate goal.
* **Direct** asks for $R_0(x)\le rH(x)$ for arbitrarily large $x$ with $r<c$. It needs no cap on twins. If a cap is included among the estimates, the worksheet still checks its consistency.
* [Calculator.rejection_positive and Calculator.exact_compatibility](Export.lean) require $r>0$ and $r\ge m(l-K\log(4/3)-a)$ with $m=1$ in the direct test. The inner test uses $r>\max(0,m(l-D_--a))$. The outer test uses $r>\max(0,m(l-D_+-a))$. A disagreement calls for more precision. A weaker pinned E22 does not erase the bound implied by E21.

A zero rejection budget is already impossible at the prime 13. Its partner 15 passes the size filter but fails the base-2 test. More generally, [Calculator.triple_floor](Export.lean) proves that each prime $q\ge5$ with $3q-2$ prime forces a distinct rejection. The [generalized Hardy–Littlewood conjecture, Green and Tao, §1, Conjecture 1.4](https://arxiv.org/pdf/math/0606088#page=5) predicts about $(2/3)H(x)$ such prime pairs. Modulo 3 the two forms lose one residue where ordinary twins lose two, doubling the local factor. The other local factors agree and the range is one third as long. [Calculator.triple_test](Export.lean) proves that the predicted lower rate would require $r\ge 2m/3$. This is a conditional comparison. It does not reject pins. The 154 test concerns different weighted counts.

[Calculator.small_errors](Export.lean) bounds the **positive** explicit two-base error by any fixed positive share of $H(y)$ at all sufficiently large scales. The proofs `Calculator.window` and `Calculator.direct` use this fact to absorb the errors in a strict margin. Both require an independently justified bound on rejections. None of the editable quantities provides that proof. See [historical comparisons](history.md).

The [inverse solver](../docs/solver.js) enumerates the allowed multipliers and projects the remaining linear inequalities by Fourier–Motzkin elimination with rational arithmetic. The example prefers the trial E20, E21 and E22, in that order, then a nearby multiplier. Each example is checked by direct substitution. Truncated endpoints have exact fractions in the expanded ranges. The Lean proofs establish the mathematical implications. The browser search and displays have separate tests.

## From the proof to the page

1. Build the checked Lean modules with the repository's pinned toolchain. Keep the replay manifest synchronized with the sources.
2. Run `python3 -B calculator/build.py --lean` in the root of the checkout. Lean reads the arithmetic definitions, including the score constants, per-class count, spacing, smooth budget and finite sieve price. The export also contains explicitly named calculator wrappers. Some combine values from the evidence or express display units. The exporter rejects an unknown arithmetic operator.
3. Run `node calculator/check.cjs` to compare the defaults, exact rational constants, the finite prefix calculations and the dependency audit. Use `node calculator/check.cjs --write` to regenerate the [map](links.csv) and [trial comparisons](probes.json) after an intentional change. Inspect the differences.
4. Run `python3 -B calculator/build.py --check` to catch stale inputs. Run `node calculator/targets.cjs` for all pin subsets, equality cases and conflicts. Run `node calculator/research.cjs`, `node calculator/browser.cjs`, `node calculator/worksheet.cjs` and `node calculator/paths.cjs` with Playwright and Chromium available for the detail tabs, worksheet and both URL layouts. For independent linear-arithmetic checks, install `z3-solver` and run `python3 calculator/independent.py`, `python3 calculator/strategy_check.py` and `python3 calculator/joint_check.py`. For the additional Lean proofs run `lake env bash calculator/replay.sh` after building the main project. The joint finite sieve does 10,120,950 phase checks. `lake env bash calculator/replay.sh core` replays the count and selection arguments without this expensive step.

The browser interprets the exported arithmetic with integer fractions. It uses floating-point numbers to draw charts, format scientific quantities, and display the exploratory logarithm in the screening tab. Lean checks the mathematical statements in the named modules. The browser, JavaScript evaluator, input edits and research hypotheses are outside that check. A local edit to a proof affects the static copy after the next successful export and build.

## Interpreting the map

The 49 rows define 2,352 ordered pairs of different rows. The map records a feed when the table expressly gives a directional use, a path when these feeds compose, and separate tags for common arguments and conditional suggestions. “No mapped transfer” means that this inventory supplies no such link. It is not an impossibility theorem. Only the probes in the JSON file report actual numerical perturbations. A feed may be a logical inclusion or an inactive numerical ceiling.

The small-prime example uses the exact 34 offsets and all prefixes of the 24 remaining small primes. The example fixes the sifting depth at 151 and the cost parameter at 151²⁸⁰. The product over primes above 156 is then empty. In the plotted range each prefix has the ceiling A times the rounded-up progression length. From the prime 67 onward, [IntervalBound](IntervalBound.lean) adds $225\cdot1690\lceil x/(10471\cdot955041577211912190)\rceil$. Keep the smaller count. Compare the prime-pattern sieving in [Sorenson and Webster, §2.2](https://arxiv.org/pdf/1807.08777#page=5). The joint phase certificate belongs to this repository. [Selection](Selection.lean) proves that a 166-integer list can lack an admissible subset of size 34. The universal length lies between 167 and 181. Values below 181 in the trial need a further theorem. The separate repeated-label experiment uses deliberately adjustable hypothetical totals. Its K must be fixed before choosing how far out to start. It is invalid to extrapolate these mock totals to every interval.

The smooth-price test requires a common trial with the hypotheses of [GapSlotLimit](../src/GapSlotLimit.lean) and a sufficiently small price on arbitrarily late intervals. A favorable slider setting supplies no such proof.
