# What two estimates would guarantee a twin?

[Load the 79% example in a local checkout](../docs/index.html#trial=%7B%22research%22%3A%7B%22f%22%3A%220.79%22%2C%22n%22%3A%220.08001%22%7D%2C%22second%22%3A%7B%7D%7D) · [Finite counts](aggregate.csv) · [Lean comparison](ChenBridge.lean) · [Sieve arithmetic](chen.md) · [The original 23 tests](surface.md)

**The conjecture is open.** An interval can contain many primes $p$ for which $p+2$ has at most two prime factors. We still need to show that some of those partners are themselves prime. Here are two ways to keep track of what could go wrong.

## Count the two kinds of composite partners

Work on $X<p\le2X$ with $p$ prime. Filter A keeps $p$ if every prime factor of $p+2$ exceeds $(2X+2)^{1/4}$. Remove partners with exactly three prime factors, counting repetitions. Write $P$ for the number left. Every surviving partner is one of three kinds.

| Count | What the partner looks like |
|---|---|
| $T$ | A prime. This is a twin pair. |
| $N$ | Two primes $q\le r$ with $q^{101}\ge r^{99}$. Call these close products. |
| $F$ | Two primes $q\le r$ with $q^{101}<r^{99}$. Call these far products. |

[Green and Tao, Theorem 6.1](https://jtnb.centre-mersenne.org/item/10.5802/jtnb.538.pdf#page=20) give a lower bound for a different count $G$. They count primes $p$ in the interval for which $p+2$ is prime or a product of two primes both exceeding $p^{3/11}$. They prove that $G$ is at least a positive constant times $2X/\log^2(2X)$ for sufficiently large $X$. The theorem does not specify a value we can enter for that constant. The paper credits Iwaniec.

For $X\ge 2048$ our [direct inclusion](ChenBridge.lean) gives $G\le P$. Indeed, if $q^{11}>p^3$, then $(2X+2)^{11}\le(2p)^{11}\le p^{12}<q^{44}$. A prime partner passes directly. Thus if $F\le fP$ for $f\le1$,

$$
T=P-F-N\ \ge\ (1-f)G-N.
$$

For instance, **if** far products account for at most 79% of $P$, and close products number at most 20% of $G$, at least 1% of $G$ starts a twin pair. We need the two caps on the same intervals arbitrarily far out. The second cap can be tested by comparing two counts directly, without estimating the unknown constant in the published theorem.

In the calculator, **View 23 tests → How many Chen primes would suffice?** recomputes the two targets when the far cap $f$ or close cap $n$ changes. If $N\le nM$ and $f<1$, it suffices that $G>nM/(1-f)$. Here $M=2C_2X/\log^2 X$, where $C_2$ is the twin-prime constant. With $f=0.79$ and $n=0.08001$ the threshold is exactly $0.381M$. This is a target for a separate population. It adds no unconditional information to the 23 tests.

The [numerical sieve calculation](chen.md) examines a way to prove $5N<G$. Its numerical checks succeed. The estimates on primes remain explicit hypotheses. In particular, the sieve calculation supplies no upper bound on $F/P$.

## Combine several intervals before charging their errors

For $Y=8\cdot 2^j$ add the counts from $(8,16],(16,32],\ldots,(Y/2,Y]$. Recompute A in each interval. Write $P_\Sigma,F_\Sigma$ for the two totals. An interval above the proposed share can be paid for by one below it. **Add the counts before taking the ratio.**

Independently, sieve all primes in $(8,Y]$ once at the final cutoff $(Y+2)^a$. Let $U_a$ be the number left, $D_a$ the number with three factors. For $1/4\le a\le1/3$ this last test is at least as restrictive as A was in each interval. Hence $U_a-D_a\le P_\Sigma$.

Let $H=2C_2Y/\log^2Y$. Suppose $U_a\ge hH$, $D_a\le dH$ and the number of close products up to $Y$ is at most $nH$, eventually. [Aggregate.lean](Aggregate.lean) proves that if $F_\Sigma-fP_\Sigma\le EH$ on arbitrarily large such endpoints, then at those endpoints, once large enough,

$$
\pi_2(Y)\ \ge\ ((1-f)(h-d)-n-E)\,H.
$$

The count $\pi_2(Y)$ includes all twin starts up to $Y$. A positive coefficient matters because $H$ diverges. Lean checks that this implies [PaperLib's statement of the twin prime conjecture](../src/TwinSpecification.lean). A positive *fixed count* alone would not suffice.

| Final cutoff | $h$ | $d$ | $n$ | $f$ | $E$ | Conditional coefficient |
|---|---:|---:|---:|---:|---:|---:|
| A, $1/4$ | 0.87960 | 0.494754 | 0.08001 | 0.79 | 0.0008 | 0.00000766 |
| B, $4/15$ | 0.7079 | 0.309 | 0.08001 | 0.79 | 0 | 0.003759 |

These hypotheses refer to totals and a common final cutoff. The original [interval calculation](surface.md) needs estimates for individual intervals. One cannot switch between the two by subtracting separate upper bounds. [QuarterCosts.lean](QuarterCosts.lean) checks the arithmetic for the proposed constants. It also proves a consequence if there are only finitely many twins. Assuming the three unsigned estimates, the share error must eventually exceed **every fixed allowance** $E<(1-f)(h-d)-n$.

## What the finite test found

For $8{,}388{,}608<p\le16{,}777{,}216$, the count reconciles exactly.

| A after removing triples | Far products | Close products | Twin pairs | Chen count $G$ |
|---:|---:|---:|---:|---:|
| 84,432 | 41,991 | 833 | 41,608 | 80,614 |

All 80,614 Chen candidates passed A. The stricter B missed 284 of them. Lean proves inclusion in B for $X\ge 2^{44}$, a sufficient threshold far above this example. In the cumulative calculation through the same endpoint we found 186,121 survivors after removing triples, 91,995 far products, 1,882 close products and 92,244 twin starts above 8.

The two relative caps passed in all 21 doubling intervals beginning at 8 through the endpoint $2^{24}$. The four original interval tests passed together on the last 15. These are observations about finitely many integers.

Run `python3 -B calculator/aggregate_check.py | cmp - calculator/aggregate.csv` at the repository root. The [checker](aggregate_check.py) uses integer comparisons, an independent trial-division check on small inputs, and rational bounds on the reference count. It truncates the product for $2C_2$ at 1,000. Multiplying all the remaining factors, including composites, gives a lower tail factor of $999/1000$ by telescoping. It bounds $\log 2$ using the positive series for $2\operatorname{atanh}(1/3)$ and a geometric remainder.

* In [aggregate.csv](aggregate.csv), `band_` means $(Y/2,Y]$. The `_sum` counts start above 8. The retained and triple counts without `band_` use the final cutoff throughout.
* `original_band_Af_Bh_Bd_n` records, in order, the 79% A far cap, B survivor floor, B triple cap and close cap. One means the rational check certifies the test. Zero means the check did not certify it.
* `aggregate_A` and `aggregate_B` use the stricter zero excess for both rows. `GT_caps` tests the 79% and 20% inequalities. `GT_margin` is $100T-G$.
* `strict_tests` checks the three rounded bounds in [the sieve calculation](chen.md), in order. `strict_far` checks $5000F\le4001P$.
