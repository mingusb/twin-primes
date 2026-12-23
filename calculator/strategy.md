# Which estimate could force a twin pair?

**New analysis.** The [full list of tests](surface.md) proves the two-filter optimum, identifies the assumptions each positive term requires and reduces every fixed rejection scale to one criterion. The [83% example](CloseStrip.lean) shows how a different estimate on excluded products would enter the filter calculation.

[Open the worksheet](../docs/index.html) · [Lean deductions](Strategy.lean) · [Independent optimizer checks](strategy_check.py) · [Local agent tools](mcp/README.md)

**Start with the partners that remain after removing small factors.** A prime $p$ starts a twin pair if its partner $p+2$ is also prime. On a suitable interval, each surviving composite partner has just two or three prime factors. How many of those composites can we account for? The calculator asks how few twins could remain if all the entered estimates hold simultaneously.

A positive answer would force a twin pair in the interval. To deduce infinitude, the hypotheses must hold **together on arbitrarily late intervals**. An early twin already makes a cumulative count positive forever. It says nothing about new pairs. No numerical setting in this worksheet establishes the missing estimates.

## One experiment, three ways to count

Take $X<p\le 2X$ with $p$ prime. Retain $p$ when every prime factor of $p+2$ exceeds $(2X+2)^{1/4}$. Four factors, counted with repetitions, would have product greater than $2X+2$. Every twin survives. Divide counts by the positive forecast $M=2C_2 X/\log^2 X$, with $C_2$ the twin-prime constant. The division fixes the units without assuming the Hardy–Littlewood asymptotic.

| Symbol | Quantity, in forecast units | Proposed constraint |
|---|---|---|
| $U$ | All survivors | $U\ge h$ |
| $D$ | Partners with three prime factors | $D\le d$ |
| $N$ | Partners $qr$ with $q\le r$ prime and $(qr)^{99}\le q^{200}$ | $N\le n$ |
| $F$ | All remaining two-factor partners | $F\le fP$ |
| $T$ | Prime partners | Minimize $T$ |
| $P$ | Survivors after removing triples, $U-D$ | $P=T+N+F$ |
| $S$ | Even factor count minus odd factor count | $S\le sU$ |
| $W$ | Score $-9$ for a prime, $3$ for a two-factor product and $-1$ for a triple | $W\le w$ |

The estimates apply to the same prime starts, cutoff, units and interval. A share is encoded as an inequality, so no division by a possibly empty pool is needed. The signed counts satisfy

$$S=U-2D-2T,\qquad W=3U-4D-12T.$$

The [partition](../src/FactorTarget.lean), [signed identity](Strategy.lean) and [weighted identity](../src/ShiftTest.lean) give three tests of the same unknown. The tests cannot be added as independent gains. For example, a two-factor partner contributes to both $S$ and $W$.

## How the minimum is computed

Put $b=1-f$ and $e=1-s$. A blank share uses the trivial cap $1$. Omit all terms involving $w$ when the score is blank. The least permitted $T$ for nonnegative real counts is the maximum of zero and

$$b(h-d)-n,\qquad eh/2-d,\qquad (3h-4d-w)/12,$$

$$\frac{b(-w-d)-n}{1+8b},\qquad \frac{-ew-2d}{2+8e},\qquad \frac{-w-d}{9}.$$

The two tests mixing shares with the score are redundant. Put $z=-w-d$. Their numerators are $bz-n$ and $ez-(2-e)d$, so each result is at most $\max(0,z/9)$ since $0\le b\le1$ and $0\le e\le2$. The interface omits them from the list of decisive estimates.

[Strategy.lean](Strategy.lean) proves the lower bounds and a zero-count construction for $d\le h$. For the general optimum, take $T$ equal to the displayed maximum and set

$$U=\max(h,T,-w-8T),\quad D=\min(d,U-T),\quad P=U-D,\quad N=\max(0,bP-T),\quad F=P-T-N.$$

Indeed $P=\max(T,U-d)$ and $U\ge -w-8T$ gives $3U-4(U-T)-12T\le w$. The bounds on $T$ give the remaining inequalities by substitution. The [solver](../docs/research.js) checks the constructed counts with exact rationals on every run. [Z3 tests](strategy_check.py) independently minimize the original linear system. These counts describe a possible table of real numbers. There need be no actual interval realizing it.

E20 estimates the cumulative twin count through $x$ from above by $(a+o(1))M(x)$. Since $M(2X)\le 2M(X)$, [band_ceiling](Strategy.lean) rules out any proposed constant minimum strictly greater than $2a$ on arbitrarily late bands. An inconsistent collection of assumptions is flagged separately.

## What would change the answer?

| Trial | $h$ | $d$ | $n$ | Sufficient far share | Sufficient signed share | Sufficient score |
|---|---:|---:|---:|---:|---:|---:|
| [Initial hypotheses](../src/ShiftTest.lean) and [close products](../src/FactorTarget.lean) | .879 | .590 | .08001 | $f<20899/28900$ | $s<-301/879$ | $w<.277$ |
| Research proposal | 1.07255 | .50062 | .08001 | $f<49192/57193$ | $s<7131/107255$ | $w<1.21517$ |

Each cutoff assumes the corresponding row's count bounds. The other two optional tests can be left blank. Equality at a strict cutoff can allow zero. With the initial inputs and no share estimate, take $D=.590$, $F=.289$, $N=T=0$. With $f=.72$, the first test instead forces at least $.00091M$ twins. At $X=10^7$, the [finite scan](../src/factor.csv) counted 49,705 far products among 99,121 remaining candidates. [Reproduce it](../src/factor_scan.py). A finite scan cannot establish a limiting bound.

The research proposal is an **unverified analytic calculation**. For the survivor floor it models sieving to $X^{1/7}$ and subtracting marked least factors at cost $4\log 2$, giving $(7/2)\log 3-4\log 2$. The triple estimate models a switch of the distinguished prime factor followed by an upper sieve. Both require analytic work. The suggested floor is rounded down and the triple ceiling up. Neither is an attributed theorem.

## How to direct a literature search

1. **Bound the far share on the filtered set.** Search for upper sieves for $p+2=qr$ with restricted factors. Check whether they control the fraction of the remaining pool, or just a total with a different denominator. A sufficiently strong absolute bound can be divided by a positive proved floor on $P$. A lower estimate for the number of almost primes in a larger pool cannot supply this floor.
2. **Audit the unsigned estimates.** See [Wu, Lemma 2.2](https://arxiv.org/pdf/0705.1652#page=6), [Bombieri–Friedlander–Iwaniec as stated by Maynard, Theorem A](https://arxiv.org/pdf/2006.07088#page=2) and [Pascadi, Proposition 4.4](https://arxiv.org/pdf/2505.00653v2#page=20). The distribution of marked factors in E19 motivates the subtraction. The required marked range and the well-factorability of the sieve coefficients after switching need verification. Use common weights before differencing. Subtracting two lower bounds is invalid.
3. **Look for signed cancellation.** Check [Hughes, Theorems 3 and 7](https://arxiv.org/pdf/2612.15815#page=3) against the precise fourth-root filter and the $X/\log^2 X$ scale, including the cost of removing any prime weight. Small error on the scale of all primes can exceed the whole filtered population.
4. **Test the alternative broad-pool method.** [The rejection test](README.md) has a concrete stress case. Every prime $q\ge5$ with $3q-2$ prime forces a distinct rejection. [Green and Tao, Conjecture 1.4](https://arxiv.org/pdf/math/0606088#page=5) predicts a contribution of $2/3$ of the forecast from that family alone. Filtering out small factors removes it for large $X$. The prediction is conjectural and never imposed on the optimizer.

This ordering prioritizes a clean population and a measurable missing inequality. It gives no probability of success. A better finite residue count, Brun upper bound or bounded-gap score cannot be substituted for a signed estimate on the filtered partners without a separate theorem.


## Combining two filters

**What would a second estimate buy us?** Use the same interval with two cutoffs. A requires every prime divisor of the partner to exceed $(2X+2)^{1/4}$ and B raises that exponent to $4/15$. B can remove triples and far products. It cannot remove a twin or a close product when $X\ge5$. For a close partner $m=p+2$ with smaller prime $q$, we have $q^{200}\ge m^{99}$. Since $m\ge8$, it follows that $q^3>2X+2$. See [Nested.common](Nested.lean). This argument works for every rational cutoff exponent between $1/4$ and $1/3$.

With filter A alone the initial count bounds leave at least $0.879-0.590=0.289$ after removing triples. Consider a proposed survivor floor $0.7079$ and triple cap $0.309$ for B. Every one of the $0.3989$ units remaining in B belongs to A. This raises A's guaranteed pool by $0.1099$. If at most 79% of A's pool consists of far products, then

$$T\ge (1-0.79)(0.7079-0.309)-0.08001=0.003759.$$

Either set of inequalities alone permits zero. The [Lean proof](Nested.lean) also checks a different sufficient test. On B a signed share of at most $1/8$ would force $T\ge 0.00070625$. The theorem `Calculator.Nested.sufficient` permits either test on each qualifying interval. Its conclusion is `PaperLib.Nat.TwinPrimeConjecture` and its analytic hypotheses remain open.

### Exact optimization

Write $i=A,B$ and $b_i=1-f_i$. Use $\delta_A=d_A$ and $\delta_B=\min(d_B,d_A)$. Increasing $D_i$ up to $\delta_i$ while holding $P_i,T,N$ fixed can only relax these constraints. For the smallest permissible pools start with

$$p_A=\max(0,h_A-\delta_A,h_B-\delta_B),\qquad
p_B=\max(0,h_B-\delta_B,b_Ap_A).$$

The last term follows from $P_B\ge T+N\ge (1-f_A)P_A$. For each $i$ take the four lower bounds

$$b_i p_i-n,\quad \frac{(1-s_i)p_i-(1+s_i)\delta_i}{2},\quad
\frac{3p_i-\delta_i-w_i}{12},\quad\frac{-\delta_i-w_i}{9}.$$

The maximum of zero and these bounds is attained. Set $P_i=\max(T,p_i)$, $N=\max(0,b_AP_A-T,b_BP_B-T)$ and $F_i=P_i-N-T$. Then $P_A\ge P_B\ge T+N$, all counts are nonnegative, and the score and share inequalities follow by substitution. The [implementation](../docs/joint.js) checks both tables on every run. An [independent linear feasibility test](joint_check.py) checks the witnesses and proves that no smaller number works in each test instance. The full optimizer is tested separately from the Lean transfer theorems.

### Where the proposed coefficients come from

The coefficients below describe a **research model**. The cited papers supply techniques and inputs to examine. None of them is being cited as proving these numerical bounds for these two filtered populations.

* For $1/4\le a\le4/15$, the proposed survivor expression is $(7/2)\log3-4\log2-2\log(3a/(2-5a))$. The first term uses a sieve up to $X^{1/7}$. For a marked least factor of exponent $t$, deduct the proposed cost $2\,dt/(t(\theta-t))$ with $\theta=\min((1+t)/2,1-3t/2)$. Integration on the two sides of $1/4$ gives the two logarithmic losses. The marked distribution estimate with these weights and exponents remains a required input. See Wu, Maynard and Pascadi above.
* For triples use sorted exponents $a\le x\le y\le z=1-x-y$. Following the direct choice of a distinguished prime in [Ibarra, `7.4, Lemma 7.1](https://doi.org/10.5281/zenodo.24545780), let $d_*=\max_{w=x,y,z}\min(1-w,(2+3w)/5)$. The trial assumes a limiting upper bound given by integrating $2/(xyz\,d_*)$ over this triangle. To justify that assumption one needs the product sieve on boxes for the interval $(X+2,2X+2]$, the correct weights, negligible repeated factors and a uniform remainder. Subtracting upper bounds at the two endpoints would be invalid.
* The lines $z=3/8$ and $5x+2y=2$ divide the triangle into five triangles after triangulation. On each, $d_*$ is affine. The integrand is log-convex because the negative logarithm of each positive affine factor is convex. Its integral is bounded above by the triangle's area times the mean of its three vertex values. Joining the midpoints divides each triangle into four. This cannot raise the bound. [Exact arithmetic](triangle_prices.py) uses rational vertices, directed rounding and a remainder bound on the logarithm series. The optional box price in that script also assumes Ibarra's independent $3.26566$ estimate on every box. The refinement table uses the direct method alone. The 89% trial separately assumes the optional price and the improved close-product cap.

At $a=4/15$ the proposed survivor floor is $0.707911174$. Five triangles give $0.308926108$ as a triple cap, which leaves room for zero at $f_A=0.8$. With 1,280 triangles the cap falls to $0.307181752$. [Nested.refined_example](Nested.lean) checks that the new trial assumptions imply

$$T\ge 0.2(0.707911174-0.307181752)-0.08001=0.0001358844.$$

The improvement is in the numerical evaluation of a candidate integral. The remaining mathematical question is whether the estimates apply to the primes.
