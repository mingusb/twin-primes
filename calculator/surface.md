# Which estimates would force infinitely many twin primes?

[Chen primes and cumulative intervals](aggregate.md) · [Sieve estimates](chen.md) · [Open the calculator](../docs/index.html) · [Reproduce the search](enumerate.cjs) · [Exact results](enumeration.json)

**The available estimates still allow zero twin pairs.** The calculator can tell us why. Suppose we prove that many candidates survive a sieve, that few have three prime factors and that few have two factors close in size. Every survivor could still have two widely separated prime factors. This is a possible table of counts. It makes no prediction about the actual primes.

There are two ways to change that answer in this calculator. We can rule out every zero-twin table for two nested filters. Or we can bound how many candidates fail a separate rejection test. [Lean proves](JointReach.lean) that the two questions reduce to **22 inequalities and one rejection criterion**. These are checks on proposed estimates. Proving one of the needed sets of estimates on arbitrarily late intervals remains open here.

## The result of combining the filters

Take a prime $p$ with $X<p\le2X$. Filter A keeps $p$ when every prime factor of $p+2$ exceeds $(2X+2)^{1/4}$. Filter B raises the exponent to $4/15$. Express all counts in multiples of the same positive forecast $M$. The forecast is a scale, so using it assumes no asymptotic formula for twins.

Every surviving partner has at most three prime factors, counted with repetitions. For a product of primes $qr$ with $q\le r$, call the product close if $q^{101}\ge r^{99}$. The other two-factor products are far. For $X\ge5$, both filters keep exactly the same twins $T$ and close products $N$. The [nesting proof](Nested.lean) also shows that B cannot have more triples or far products than A.

For each filter $i$, let $U_i$ be its survivors and $D_i$ its triples. Write $P_i=U_i-D_i=T+N+F_i$, where $F_i$ counts the far products. A trial supplies $U_i\ge h_i$, $D_i\le d_i$, $N\le n$ and any of the following upper bounds.

| What the estimate measures | Inequality |
|---|---|
| Far share after removing triples | $F_i\le f_i P_i$ |
| Excess of two-factor partners over primes and triples | $P_i-D_i-2T\le s_i U_i$ |
| Score of −9 for primes, +3 for two factors, −1 for triples | $3P_i-D_i-12T\le w_i$ |

Blank shares use the trivial upper bound 1. A blank score removes that constraint. Shares are inequalities even when a population is empty.

**Example.** Suppose B has at least 0.7079 survivors and at most 0.309 triples per forecast unit. Then A has at least $0.7079-0.309=0.3989$ partners left after triples. If at most 79% are far, and close products contribute at most 0.08001, the remaining count is at least

$$T\ge(1-0.79)(0.7079-0.309)-0.08001=0.003759.$$

This is test 3. The four estimates would have to hold together at arbitrarily large sizes. The 79% is a proposed upper bound on a fraction of the survivors. It is neither an observed frequency nor a probability of proving the conjecture.

## All 22 filter inequalities

Set $x=h_A-d_A$, $y=h_B-d_A$, $z=h_B-d_B$ and $u=(1-f_A)x$. The inputs labelled A, Cross, B and Shared in the calculator are $x,y,z,u$. An A triple ceiling also applies to B. A lower bound on the twins and close products in A also applies to B. These two transfers explain the mixed terms.

Define the following contributions to a lower bound on $T$.

$$
L_i(p)=(1-f_i)p-n,\qquad S_i(p,d)=\frac{(1-s_i)p-(1+s_i)d}{2},
$$

$$
W_i(p,d)=\frac{3p-d-w_i}{12},\qquad V_i(d)=\frac{-d-w_i}{9}.
$$

| Test numbers | Expression | Inputs, in order |
|---|---|---|
| 1–3 | $L_A$ | $x,y,z$ |
| 4–5 | $L_B$ | $y,z$ |
| 6–8 | $S_A$ | $(x,d_A),(y,d_A),(z,d_A)$ |
| 9–12 | $S_B$ | $(y,d_A),(z,d_B),(u,d_A),(u,d_B)$ |
| 13 | $V_A$ | $d_A$ |
| 14–16 | $W_A$ | $(x,d_A),(y,d_A),(z,d_A)$ |
| 17–18 | $V_B$ | $d_A,d_B$ |
| 19–22 | $W_B$ | $(y,d_A),(z,d_B),(u,d_A),(u,d_B)$ |

Take the maximum of zero and the applicable terms. A value above the E20 cap means the bounds conflict. If the maximum is positive and consistent, the estimates would force a positive twin count. Adding these lower bounds would double-count the same pairs.

**Why the list is complete.** Fix a proposed $T=t\ge0$. Use $D_A=d_A$, $D_B=\min(d_A,d_B)$, $P_A=\max(t,x,y,z)$ and $P_B=\max(t,u,y,z)$. Choose $N=\max(t,(1-f_A)P_A,(1-f_B)P_B)-t$. Finally take $F_i=P_i-t-N$. These numbers satisfy every constraint exactly when every listed expression is at most $t$.

* [Surface.complete](Surface.lean) proves both directions over any linearly ordered field. It characterizes all feasible values, including equality at zero.
* [Surface.irredundant](Independence.lean) supplies 22 rational examples. On each, exactly one list entry is positive and $T=1$ is feasible. Omitting that entry from this list would change the answer. This does not claim that no shorter mathematical notation exists.
* [Surface.applies and Surface.solve](ApplySurface.lean) link the bounds to the actual prime counts and [PaperLib’s statement](../src/TwinSpecification.lean). They require arithmetic hypotheses on common intervals with unbounded starting points. A compatible table of real counts need not occur among the primes.

## Test 23 works at every fixed scale

The separate rejection method retains a prime start $p$ if $p+2$ is prime or is a product $qr$ of primes with $q^4\le r^3$. Let $R(x)$ count retained partners through $x$ that fail the base 2 or base 3 test. The earlier [direct proof](Export.lean) controls composites that pass. Write $H$ for the forecast and suppose the retained count is eventually at least $cH(x)$.

For any fixed positive integer $m$, it suffices to have $R(my)\le rH(y)$ for arbitrarily large $y$ with **$r<mc$**. Choose $s$ strictly between $r/m$ and $c$. If $R(x)>sH(x)$ at every sufficiently large $x$, the [rate comparison](Export.lean) would imply $ms\le r$, a contradiction. Hence the direct test succeeds at some $s<c$. Taking $m=1$ proves the converse.

At $m=10$ the default conditional supply $c=0.353001361058$ gives $r<3.53001361058$. To force a pair **inside** $(y,10y]$ the earlier window test also pays for previous twins and has the tighter cutoff $0.337264406662\ldots$. These conclusions differ. Increasing $m$ scales the rejection estimate as well as the budget. It never raises the threshold per unit of $H(my)$ in the limit.

[JointReach.lean](JointReach.lean) proves the conversion for actual cumulative counts, even beyond the 15 slider choices. E20 remains useful for checking other supplied assumptions. The new implication itself requires no prior twin ceiling. Positive numerical room never supplies the missing estimate for $R$.

## What the parameter sweep found

The [coefficient menu](enumeration.json) has three survivor floors in A, two in B, eleven triple ceilings per filter and five close-product caps. All $3\times2\times11^2\times5=3,630$ combinations allow zero when the far-share and signed estimates are absent. [The zero construction](JointReach.lean) proves that this persists for arbitrary such inputs. Take all triples and close counts equal to zero, with the same sufficiently large number of far products in both filters.

| Illustrative assumptions | Far share in A that would suffice, rounded down | Test |
|---|---:|---|
| Original A alone | below 72.3148% | 1 |
| A alone with direct triple refinement | below 79.2844% | 1 |
| Original counts in both filters | below 79.9423% | 3 |
| More precise estimates in B | below 80.0339% | 3 |
| The preceding B estimates with a new close-product cap | below 83.7988% | 3 |
| Strongest A assumptions in this menu, including the optional price | below 89.0602% | 1 |

A larger tolerated share trades a weaker requirement on far products for stronger assumptions elsewhere. The 89% example needs no B input. See the [price calculations](triangle_prices.py) and [source and scope notes](strategy.md#where-the-proposed-coefficients-come-from).

### The new cutoff for close products

The [factor restriction](../src/FactorRange.lean) in E22 and E23 can be used at a new cutoff. [CloseStrip.increment](CloseStrip.lean) proves that for $X\ge5$ the number of close products is exactly the increase in excluded partners between $X$ and $2X$ at exponent $99/101$. Equality on the factor boundary would require $q^{101}=r^{99}$ for primes, which is impossible.

If the cumulative excluded count $E$ is eventually at most $pH$, then for any $n>p$ there are arbitrarily large $X$ with $E(2X)-E(X)\le nH(X)$. Otherwise, since $H(2X)\le2H(X)$, the nonnegative slack $pH(X)-E(X)$ drops by at least $(n-p)/n$ at every doubling. The decrease follows from the fact that every violating increment is an integer at least one. No two upper bounds are subtracted.

For the 83% example the new input is a [strip estimate](../src/StripTransfer.lean) at $99/101$ with coefficient $3.246034$ from the [proposed method](../src/sieve-count/README.md). The existing $3/4$ estimate alone does not justify it. The other trial prices use the [alternative product sieve](../src/sieve-count/LICHTMAN.md), the [earlier coefficient](../src/SieveUnrounded.lean), or 4. Each needs its own applicability at this cutoff. [CloseStrip.example83](CloseStrip.lean) proves the complete *conditional* implication when the other three bounds hold eventually, so they apply on the chosen intervals.

## How to repeat the search

Run these commands from the repository root. The JavaScript enumeration uses only Node.js. The independent linear-program checks require Python and `z3-solver`.

```sh
node calculator/enumerate.cjs --check
node calculator/grid.cjs slider 0
node calculator/grid.cjs rank '{"m":10,"credits":100}'
python3 -B calculator/surface_check.py
lake env bash calculator/replay.sh core
```

* [Grid.lean](Grid.lean) proves that mixed-radix indexing and decoding are inverse operations. This also holds after filtering the indices by any validity predicate. The [indexer](grid.cjs) uses every slider width in the live schema. The product is 7756763289881415286189672776960000000000000000000. Its optional typed-entry index adds the two methods, a multiplier pin, both stored rejection inputs, three more pins and all eleven filter inputs. Exact decimal and fraction spellings can describe the same number. The text index includes empty fields and skips invalid words. The proof covers the indexing algorithm. JavaScript parsing and rendering are tested separately.
* [The sweep](enumerate.cjs) checks that the 25 sliders and 49 rows occur exactly once in the worksheet inventory. It compares sorted threshold lists and factors independent calculations. In particular, it checks all 12 label counts at each sieve configuration before omitting that duplicate dimension from the price test. Its output counts specific comparisons. It does not visit every possible web page or count distinct mathematical arguments by multiplying unrelated panels.
* The 2,304-mask audit takes every subset of the 11 possible filter inputs and every subset of the four rejection pins at each of 16 scales. A dropped survivor floor becomes zero. A dropped triple or close ceiling can grow without bound. A dropped share or score reverts to its trivial limit or is omitted. When $s=-1$, the coefficient $1+s$ vanishes and the corresponding standalone triple cap is unnecessary. The [implementation](../docs/surface.js) retains a positive term when its necessary inputs remain. A missing upper bound with a nonzero coefficient can always be chosen large enough to suppress its dependent terms. Missing fields may lead to repeated masks. In the 79% trial there are 64 distinct subsets of the six supplied estimates. Only four exclude zero and each contains the same four essential inputs.
* [Independence.lean](Independence.lean) supplies a separate input for every filter inequality. On that input it is the only positive inequality. The sweep checks every one against the JavaScript engine. With Playwright and Chromium installed, run `node calculator/research.cjs` to enter those same inputs in the browser and check which rows the page highlights. The calculator uses exact rational comparisons and rounds displayed lower bounds down. Hover over a value for the fraction.
* [Independent checks](surface_check.py) solve the original count constraints for every subset in eight example specifications. They require both infeasibility below the claimed minimum and feasibility at it. This is a check on the implementation. The universal mathematics is in the Lean files.
