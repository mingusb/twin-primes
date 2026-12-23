# Distribution for the prefix sums

This note proves the weighted remainder estimate used in [README.md](README.md). All powers in a statement about a rectangle are relative to its upper product $X$. Constants may depend on fixed grids and slack parameters. The arguments for small and large factors below allow independent restrictions on the two prime variables.

## The estimate required

For odd $d$ define
$$
 R(d)=\sum_{r,q\text{ prime in their intervals}}
 \left(\mathbf1_{rq\equiv2\bmod d}
      -\frac{\mathbf1_{(rq,d)=1}}{\varphi(d)}\right).
$$
The second indicator is always one for the moduli in our final application. Retaining it is essential during convolution. Each of the following coefficient sequences satisfies
$$
 \sum_d c(d)R(d)\ll_A X/(\log X)^A
 \quad\text{for every fixed } A>0.
 \tag{7}
$$

A sequence fixes the number $k$ of prefix factors in a grid cell and a constant total level $X^\theta$. Write $d=d_0 m$, where $d_0$ consists of these $k$ decreasing prime factors. Impose the cell and actual order on $d_0$. On $m$ use the ordinary upper or lower Rosser weights of level $X^\theta/d_0$, with every prime of $m$ strictly below the specified cutoff. The cutoff is $X^e$ or the last prefix prime. No prefix factor is below the cutoff. Require $d$ odd. Then $c(d)$ is the residual weight if all tests pass, zero otherwise. This description has no multiplicities, since the prefix is uniquely determined.

Use the standard squarefree supports of [Pascadi, arXiv:2505.00653v2, Definition 5.1](https://arxiv.org/pdf/2505.00653v2). On an ordered list of exponents $a_i$ an upper support tests $\sum_{i<j}a_i+3a_j\le\theta$ for odd $j$. A lower support uses even $j$ and also $2a_1\le\theta$. The latter test is automatic in all our lower applications since $s>2$. Each weight equals the Möbius function on its support. Either support satisfies the weaker square tests
$$
 \sum_{i<j}a_i+2a_j\le\theta\qquad\text{for every }j.
 \tag{8}
$$
For an untested index after the first this follows by the preceding cubic test and the ordering. These formulas are applied to the residual list with $\theta$ reduced by the sum of the prefix exponents. Endpoints of real level inequalities can be handled with either consistent convention.

We first give the factorization for each allowed $d$. We then show why factorization on this support gives (7) for these specific coefficients. Pointwise support information alone would be insufficient for arbitrary coefficients.

## Factorization of individual moduli

Choose $0<\delta<10^{-5}$ sufficiently small compared with all fixed cell margins. For every $X^{2\delta}\le N\le X^{1/3+\delta}$ we require a splitting $d=d_1d_2d_3$ with
$$
 d_1\le N X^{-\delta},\qquad N^2d_2d_3^2\le X^{1-\delta},
 \qquad N^2d_2^5d_3^2\le X^{2-\delta}.
 \tag{9}
$$
These are precisely the conditions in Pascadi §5 before Proposition 5.2.

* At $k=0,1,2$, use the respective signs $+,-,+$ and $\theta=\theta_*<3/5$ of the main note. The prefix satisfies the first upper cubic test if present, since $3t<\theta_*$. The residual parity is exactly the upper parity on the full list. Thus every modulus is in the upper support of level $X^{3/5-50\delta}$ once $\delta$ is small enough. Apply Proposition 5.2. The empty product also satisfies (9).
* At $k=3$ on the retained triples, or $k=4$ at their fallback level, use $\theta<A$ close to $A$ with $\theta>h+2v$. The prefix satisfies (8). Indeed $2t$ and $t+2u$ are at most $3t\le(1+t)/2\le A$ with strict room since $t\le c'<1/5$, and $t+u+2v$ and $h+2w$ are at most $h+2v$. The residual squares follow from (8) at the reduced exponent. Apply Proposition 5.5 with $t<1/4$ and the three-factor alternative. On the retained cells the level is strictly below the $\delta$-dependent (5.8) by at least $2\delta$ for sufficiently small $\delta$. This uses compact interior cells before taking any limits.
* For a better four-factor candidate, choose $\Theta<C_*(S)$ near it, strictly above $A$ and all the left sides of (4). Take $\theta\le\Theta-2\delta$ near $\Theta$ with those same strict inequalities. All full-list squares hold as before. Put the selected factors of exponent sum $S$ in $d_2$. Then $2\Theta-1\le S\le(2-2\Theta)/3$ and $1/2<\Theta<5/8$. Let $D_1=N X^{-\delta}$ and $D_3=\max(1,X^{\Theta-\delta}/(N d_2))$. Place the remaining prefix factors, in decreasing order, and then the residual list into $d_1,d_3$. At each step the next prime squared is at most $X^\theta/(d_2d_1d_3)$. For the remaining prefix this is (4) with strict slack, and for later primes it is the residual square condition. This quantity is at most $(D_1/d_1)(D_3/d_3)$. Thus at least one bin can take that prime. Pascadi Lemma 5.7 proves (9) from this splitting, including the case $D_3=1$ where Lemma 5.6 may choose a different splitting. It is important here to use the actual raised level with slack in (4).

The choices depend on $N$, which is allowed. An individual occupied cell permits a uniform choice of $\delta$ by the strict inequalities and compactness. Grid conditions can be taken as fixed intervals for each prefix variable with exact order imposed separately. For the fourth fallback subtract the union of better subcells from the whole triple cell times the remaining interval. Finite sums and differences of such restrictions preserve (7).

## From a splitting to a convolution of coefficients

The next argument uses the support and the explicit tests for the ordinary Rosser weights. It avoids identifying residual weights with a shifted family of preassigned programmable weights.

Choose a fixed $0<\kappa<\min(e/2,\delta/1000)$. Keep each prime $>X^\kappa$ as a separate variable. In the remaining decreasing prime list form consecutive groups, ending each as soon as its product reaches $X^\kappa$, or at the end of the list. Each group product is $\le X^{2\kappa}$. There are $O(1/\kappa)$ variables all told. Fix their types and dyadic intervals and the parity of each group size. This costs a power of $\log X$. Each small group variable is the squarefree integer equal to its product. The group boundaries are unique. The stopping rule is a condition on the product and its least prime, with the lower threshold waived on the last group. Strict ordering across boundaries can be tested by comparing the least prime of one variable and the greatest prime of its successor. These conditions exclude shared primes exactly.

Inside a group keep the maximum of the tested partial products times the cube of the current prime at the relevant places, using 1 if there is no test. The parity tags determine every tested place. A cubic condition for the group is that this maximum times all preceding variable products is at most $X^\theta$. This includes the prefix and is exactly the residual test. The optional first square condition and the cutoff relative to the last prefix prime are handled in the same way. The full product bound $d\le X^\theta$ may also be imposed. The sign of $\mu(m)$ is fixed by the tags.

Every remaining cross-variable test can be separated with a polylogarithmic cost in absolute coefficients. For instance for an integer product compared with $X^\theta$, use the threshold $\lfloor X^\theta\rfloor+1/2$. For a strict comparison of two prime sizes, equal primes have equal rounded logarithms. All quantities being compared have polynomial size in $X$, with fixed exponents. Round logarithms to integer multiples of $X^{-B}$ with a sufficiently large fixed integer $B$. Distinct products being compared, or a product and its half-integer threshold, have logarithmic distance at least an inverse power of $X$, so this preserves the tests exactly. Choose a cyclic group of polynomial order greater than four times the range of all relevant rounded sums. The interval indicator on that group has Fourier coefficients of absolute sum $O(\log X)$, by the geometric progression formula. Expanding it separates the factors into one-variable phases of modulus one. The fixed number of tests gives $(\log X)^{O_\kappa(1)}$ total absolute coefficient mass. This argument needs no restriction on individual Fourier frequencies in the convolution theorem.

Before expanding, discard dyadic type patterns with empty support. For any nonempty pattern and a fixed $N$, choose one genuine tuple and factor its product by (9). Retain the assignment of the large individual prime variables to the three factors. Let $m_i$ be the part of the small-prime product originally sent to $d_i$. Reassign the small groups consecutively, taking the first cut at the first cumulative product $\ge m_1$ and the second at the first cumulative product $\ge m_1m_2$. Allow the empty initial segment. Each assigned group product in position $i$ is at most $X^{2\kappa}m_i$. This assignment of the **variables** is now fixed for the whole dyadic pattern. Replacing the witness values by any values in their dyadic ranges costs a factor at most $2^{O(1/\kappa)}$, even for tuples that the Fourier expansion will eventually cancel. Thus each new factor is at most $X^{3\kappa}$ times the corresponding old one for sufficiently large $X$.

Group the separated variables according to this assignment and split the three products into dyadic intervals $q_i\sim Q_i$. An empty group gives a point mass at 1. The coefficients are divisor-bounded, supported on odd integers, and the ranges satisfy
$$
 Q_1\le N X^{-\epsilon},\qquad
 N^2 Q_2 Q_3^2\le X^{1-15\epsilon},\qquad
 N^2 Q_2^5 Q_3^2\le X^{2-40\epsilon}
 \tag{10}
$$
with, for instance, $\epsilon=\delta/100$. Indeed the largest loss in the powers in (9) is $21\kappa$. This is Pascadi (4.15). One may take a smaller positive $\epsilon$ if necessary.

## Reduction of the two prime variables

Here are useful bounds for errors and divisor weights. For $z\asymp X$, odd $d\le X^{0.65}$, put
$$
 W(d,z)=\mathbf1_{d\mid z-2}+1/\varphi(d).
$$
For each fixed $B$,
$$
 \sum_{d,z} W(d,z)(\tau(d)\tau(z))^B\ll_B X(\log X)^{O_B(1)}.
 \tag{11}
$$
Indeed the $z$ sum of $W$ at fixed $d$ is $O(X/\varphi(d))$, and the $d$ sum at fixed $z$ is $O(\tau(z-2)+\log^2 X)$. Apply Cauchy–Schwarz and the usual fixed divisor moments, using $d/\varphi(d)\le\tau(d)$. In applications $z$ is a product of a bounded number of variables, so the number of representations with fixed $z$ is bounded by a fixed power of $\tau(z)$. The same holds for $d$. After the separation above, a whole dyadic pattern still has product $d\le X^{5/8}2^{O_\kappa(1)}$, by comparison with its witness. Thus (11) applies after separation as well. It permits all divisor-bounded coefficient factors to be truncated at high powers of $\log X$ at arbitrary logarithmic saving, since the exceptional weight is bounded by a higher divisor moment divided by that power. In the applications to Proposition 4.4 below the particular single coefficient that needs Siegel–Walfisz is already bounded after division by $O(\log X)$. Truncate only the other factors.

Similarly if a set of $z$'s of cardinality $O(X/\log^B X)$ is discarded, its contribution has any prescribed logarithmic saving by taking $B$ sufficiently large and applying Cauchy–Schwarz to the fixed-$z$ bound. This estimate is used **before** the expansions depending on the discarded sets. In particular it is applied to the union of boundary strips.

Replace the prime indicators by von Mangoldt weights with the restriction $P^-(n)\ge z_0=X^{1/(\log\log X)^3}$. Partial summation in the two independent intervals removes the logarithms on primes. The prime powers of exponent at least two contribute on $O(X^{1-\eta})$ products for some fixed $\eta>0$, as both variables exceed $X^{0.39}$. Hence (11) handles them. We need estimates uniform in both interval endpoints.

Apply the Heath-Brown identity separately with $k=3$ to each variable, taking its own upper scale for the short Möbius factors. For clarity the identity for $n\le T$ is
$$
 \Lambda(n)=\sum_{j=1}^3(-1)^{j-1}{3\choose j}
 \sum_{\substack{n=m_1\cdots m_j n_1\cdots n_j\\m_i\le T^{1/3}}}
 \mu(m_1)\cdots\mu(m_j)\log n_1 .
$$
This follows by truncating $\mu$ at $T^{1/3}$, expanding the cube of the difference between the convolution identity and the convolution of the truncated function with the constant 1, and using that the cube vanishes for $n\le T$. The roughness condition applies separately to every factor.

Split the at most twelve variables into dyadic intervals, then into intervals of ratio $1+(\log X)^{-B}$. Keep also the original cutoffs on the individual short Möbius variables. Cells intersecting a boundary of one of the original two product intervals have one of their products within relative $O((\log X)^{-B})$ of that endpoint. Their union costs $O(X/\log^A X)$ by the preceding bound, since there are at most $O(X/\log^B X+X^{0.61})$ possible products $z$ in those strips. Choose $B$ first for this bound. The number of remaining cells costs a fixed log power to be absorbed by the later estimates. On each cell the individual variables are independent.

### A factor of intermediate size

If any of the dyadic sizes $N$ lies in $[X^{2\delta},X^{1/3+\delta}]$, take that individual factor as $n$. Group all other factors into $m$, using dyadic subdivisions if needed, with $MN\asymp X$. The coefficient of $m$ is divisor-bounded up to logarithms. The coefficient of $n$, with logarithm scaled down if present, is a rough interval indicator, possibly multiplied by $\mu$ or a scaled logarithm. It satisfies Pascadi Definition 4.3.

For that last assertion, large progression moduli beyond a sufficiently high log power are trivial by counting integers in the progression and using $\varphi(q)\gg q^{1/2}$. A coprimality restriction with an auxiliary integer $d'$ removes $O(\tau(d')N/z_0)$ terms since only prime factors $\ge z_0$ can matter. For moduli at most a fixed log power, use nonprincipal characters and the usual Siegel–Walfisz estimate for the Möbius function, or the elementary character sum estimate for 1. To insert the roughness restriction use the exact convolution identities
$$
 \mathbf1_{P^-(n)\ge z_0}=\sum_{\substack{a\mid n\\P^+(a)<z_0}}\mu(a),
 \qquad
 \mu(n)\mathbf1_{P^-(n)\ge z_0}
 =\sum_{\substack{a\mid n\\P^+(a)<z_0}}\mu(n/a).
$$
The $a\le \sqrt N$ sums cost at most a harmonic sum times an arbitrary logarithmic saving, uniformly on subintervals by differencing and partial summation. For larger $a$, the elementary Rankin estimate
$$
 \sum_{\substack{a>X^\xi\\P^+(a)<z_0}}\frac1a
 \le X^{-\xi/\log z_0}\prod_{p<z_0}(1-p^{-1+1/\log z_0})^{-1}
 \ll_{\xi,A}(\log X)^{-A}
 \tag{12}
$$
holds for every fixed $\xi>0$. Indeed $p^{1/\log z_0}\le \exp(1)$ in the product, so it grows at most as a fixed log power. The convention is that 1 is both smooth and rough. The same argument treats logarithms by partial summation.

Now perform the coefficient factorization above for this $N$. After the harmless truncations and rescalings justified by (11), the three modulus coefficients and the two variable coefficients are 1-bounded. Apply Pascadi Proposition 4.4 with $a=2$, (10), and $MN\asymp X$. The arbitrary power saving in the logarithm absorbs the fixed expansions and dyadic subdivisions. This proves (7) in this case.

### Two long interval variables

Otherwise all Möbius variables have sizes below $X^{2\delta}$, since their individual upper limits are at most $X^{0.61/3}$. There must be a long factor on each side, since each original prime variable exceeds $X^{0.39}$ and there are at most six factors on that side. There can be only two long factors in total, since three exceeding $X^{1/3+\delta}$ would be too large. Each long factor is an interval variable with roughness, possibly a logarithm, and the product $m$ of the others is at most $X^{21\delta}$ when $X$ is large. We may use the original $c(d)$, without any Fourier decomposition.

On each long variable insert the first roughness identity above and truncate its smooth divisor $a_i$ at $X^\delta$. Discarded terms lie on products $z$ having some smooth divisor $>X^\delta$. There are $O_A(X/\log^A X)$ such integers by (12) for arbitrary $A$. The multiplicities of all discarded divisor sums are bounded by fixed powers of $\tau(z)$, so (11) applies. For fixed short variables and retained $a_1,a_2$, the count reduces to two independent, possibly weighted intervals $I,J$, imposing the congruence $ij\equiv 2/(ma_1a_2)\pmod d$ if $(ma_1a_2,d)=1$. Otherwise both original terms vanish. Partial summation handles either or both logarithms.

For reduced $b$ modulo $d$, the standard incomplete Kloosterman bound for any intervals gives
$$
 \left|\sum_{i\in I,j\in J}
 \left(\mathbf1_{ij\equiv b\bmod d}
       -\mathbf1_{(ij,d)=1}/\varphi(d)\right)\right|
 \ll d^{1/2}\tau(d)^{O(1)}\log^2(2d).
$$
Indeed complete both interval indicators by Fourier expansion modulo $d$. All terms with either frequency zero cancel. For nonzero representatives $|h|,|k|\le d/2$ the normalized coefficients are $O(1/|h|)$ and $O(1/|k|)$. Apply the Weil bound $\tau(d)\sqrt{d(h,k,d)}$ to the complete Kloosterman sums. The harmonic double sum with $(h,k,d)^{1/2}$ is bounded by summing over common divisors. The main-term transform uses two Ramanujan sums, bounded individually by $(h,d),(k,d)$, and satisfies the same claimed estimate. The modulus 1 gives zero.

Summing the bound in absolute value over $d\le X^{5/8}$, both truncated divisors and all short variables costs at most
$$
 X^{15/16+23\delta+o(1)}.
$$
This is a power saving. The argument is the two-interval variant of the divisor-function case in [Maynard, arXiv:2006.07088, Proposition 5.2 and §7](https://arxiv.org/pdf/2006.07088). It permits both logarithms and independent short windows. Thus both alternatives prove (7), including the needed endpoint uniformity.
