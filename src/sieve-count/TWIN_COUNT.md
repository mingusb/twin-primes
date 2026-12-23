# Superseded candidate upper bound for the number of twin primes

**Historical calculation.** [Ibarra, Proposition 8.2 and Theorem D](https://doi.org/10.5281/zenodo.24545780) already uses the signed score below with its exact negative-part repair and obtains the stronger 3.18703. Credit for this construction belongs to Ibarra. The proposed new step in [appendix L](../../PrimeWindows-Research.pdf) prices an additional pair range, isolated in [PairSplit](../PairSplit.lean). See the [conditional proof](../PairSource.lean) and the [independent mass check](SLICE.md).

The question is how many primes $p\le x$ can have $p+2$ prime. Let their count be $\pi_2(x)$ and put

$$C=2\prod_{q>2,\ q\ {\rm prime}}\left(1-\frac{1}{(q-1)^2}\right),\qquad H(x)=\frac{Cx}{\log^2x}.$$

The candidate is $\limsup \pi_2(x)/H(x)\le 3.189662$. The comparison is with [Pascadi, §5, table for the twin-prime estimate](https://arxiv.org/pdf/2505.00653v2), which reports 3.20254 and rounds up to 3.203. This is an **upper bound** problem. Even a valid improvement allows zero twins in every sufficiently late interval. It would give no smaller gap between consecutive primes.

**Status.** This is a proposed argument for review. The Lean files [TwinBins](../TwinBins.lean) and [TwinCap](../TwinCap.lean) prove the pointwise covering argument and the transfer from two explicit analytic hypotheses. The programs below bound the integrals. Neither check proves the uniform distribution estimates. The parts that merit particular scrutiny are the separation of the modulus weights in [the distribution argument](DISTRIBUTION.md), the fourth choice of groups and its use on both kinds of input below. We make no priority claim.

## Reproduce the arithmetic

Run these commands from this directory with Python 3.10 or later. No third-party package is needed.

~~~sh
python3 -B compute.py > check.json
cmp check.json ../evidence/count_trial.json
python3 -B compute.py --fresh > independent.json
cmp independent.json ../evidence/count_trial.json
~~~

The first command reuses twelve rational subintegrals from [coefficients.json](coefficients.json). The full command recomputes them, checks equality before use and recomputes the coefficient for the products. It sends progress to standard error. Both recompute the signed main terms and every correction pattern.

| $d$ | $e$ | Line terms | Signed sum $S$ | Weighted volume $V$ | $(S+3.246034 V)/5$ rounded up |
|---:|---:|---:|---:|---:|---:|
| 0.24589 | 0.27500 | 15.275431125 | 15.363605368 | 0.188897323 | 3.195355 |
| 0.26096 | 0.27434 | 15.212210555 | 15.300384798 | 0.199605018 | 3.189662 |

The second choice accepts a larger correction. The decrease in the signed sum more than covers its cost. Both use $a=0.12313,\ b=0.163$ and the limit $c\uparrow 1/5$. In the formulas for the limiting integrals write $c=1/5$. The actual sieve first takes a fixed $c'<c$ near $c$.

## 1. Why the correction suffices

Restrict to $x/\log^4 x\le m=p+2\le x$, $p$ an odd prime. The discarded starts contribute $o(H(x))$. For each distinct prime divisor $q$ of $m$ write $t=\log q/\log x$. Assign zero if any $t<a$. Otherwise let $A,B,J,L,E$ count the exponents in the five successive bands with endpoints $a,b,c',d,e,\infty$. Include each left endpoint. Put $k=A+B$. For an integer in this set use the score

$$w=4+\mathbf1_{A=0}-3k-2J-L+\binom{k}{2}+AJ+\mathbf1_{A>0}(k-1).$$

If $m$ is prime and $m\ge x^e$, then $w=5$. For each pattern add $R=\max(0,-w)$, the least correction making $w+R\ge0$. Thus five times the number of twin pairs is bounded by the sum of the scores and the sum of the corrections, apart from the initial and endpoint terms. Lean proves the inequality with the initial term explicit, even for nonsquarefree integers.

To see where this score comes from, let $S_h(z)$ count starts with $h\mid p+2$ and no prime below $x^z$ dividing $(p+2)/h$. In the next display $t,u$ in subscripts mean primes of those exponents, while the inequalities refer to the exponents. Write $S(z)=S_1(z)$. The sum of scores is

$$
\begin{aligned}
 &4S(a)+S(b)
 -3\sum_{a\le t<c'}S_t(a)-2\sum_{c'\le t<d}S_t(a)-\sum_{d\le t<e}S_t(a)\\
 &+\sum_{a\le u<t<c'}S_{tu}(a)
 +\sum_{c'\le t<d,\ a\le u<b}S_{tu}(a)
 +\sum_{a\le u<b,\ u<t<c'}S_{tu}(u).
\end{aligned}
$$

The last term selects the **smallest** prime divisor and one other divisor below $x^{c'}$. It contributes $k-1$ exactly when $A>0$. These are the first eight terms in the weighted inequality of Wu as presented by [Lichtman, §6](https://msp.org/ant/2025/19-1/ant-v19-n1-p01-s.pdf). We replace the remaining terms by a direct count of the negative patterns. We use no numerical bonus from a double sieve.

## 2. Price the signed sum

Write $\mathcal F(z,\lambda)=e^{-\gamma}F(\lambda/z)/z$ and similarly $\mathcal f$ for the usual linear sieve functions. See [the product calculation](README.md) for the differential equations, the exponent $A(t,u,v)$, the raised exponent $B(t,u,v,w)$ and formulas (3) and (6). Below $A(t,u,v)$ denotes a level and $w$ in integrals denotes a fourth prime exponent. Take $D=5/8$ and set

$$
\lambda(t)=
\begin{cases}
 D-t &t<c,\\
 \min((1-t)/2,1-5t/2)&t\ge c .
\end{cases}
$$

The ideal line terms, in units of $H(x)$, are

$$
\begin{aligned}
 T={}&4\mathcal F(a,D)+\mathcal F(b,D)\\
 &-\left(3\int_a^c+2\int_c^d+\int_d^e\right)\mathcal f(a,\lambda(t))\frac{dt}{t}\\
 &+\iint_{a\le u<t<c}\mathcal F(a,D-t-u)\frac{dt\,du}{tu}\\
 &+\iint_{c\le t<d,\ a\le u<b}\mathcal F(a,\lambda(t)-u)\frac{dt\,du}{tu}\\
 &+\iint_{a\le u<b,\ u<t<c}\mathcal F(u,D-t-u)\frac{dt\,du}{tu}.
\end{aligned}
$$

The distinction between the two ranges of $t$ matters.

* For $t\ge c'$ use a level just below $\theta(t)=\min((1+t)/2,1-3t/2)$ for the total modulus, with the appropriate sign on the residual sieve. The well-factorable square conditions for the prescribed factors hold since $2t<\theta(t)$ up to $e$, and $t+2b<\theta(t)$ up to $d$. Also $2a<\theta(t)-t$ up to $e$ and $a+b<\theta(t)-t$ up to $d$. These strict inequalities allow a finite grid with slack. Apply the first alternative of Pascadi's Proposition 5.5 and the coefficient decomposition below.
* For the remaining terms expand downward to the same cutoff $\sigma=1/500$. Use Buchstab's identity until three factors have been specified. The terms with zero, one and two factors have signs $+,-,+$ and cutoff $\sigma$. They obey the full upper support at a common level between $\max(0.59,3c')$ and $0.6$. For example the first cubic test follows from $3t<0.6$ with room, and the residual lower weights at the one-factor stage test the even residual positions. Use Proposition 5.2 as in [the distribution argument](DISTRIBUTION.md). Replacing only their **main terms** by those at $D$ costs less than $10^{-10}$ in total. Indeed the sieve indices are above 90, so the Dickman bound in the product calculation applies with multiplicity at most five.

At a triple $\sigma\le v<u<t<c'$ the multiplicity of the negative term $S_{tuv}(v)$ is

$$
 4\mathbf1_{t<a}+\mathbf1_{t<b}
 +3\mathbf1_{t\ge a,\ u<a}
 +\mathbf1_{u\ge a,\ v<a}
 +\mathbf1_{a\le u<b}.
$$

These contributions respectively come from the two unconditioned sums, the single-factor terms below $c'$, and the two double-factor terms below $c'$. This identity also specifies the multiplicity at the fourth step. Applying the integral identities for $F,f$ backwards gives $T$ if all triple main terms are taken at $D$. At the triple level actually available the loss is the integral in (3), excluding its first term and multiplying the integrand by the displayed multiplicity. On the active triples with $A(t,u,v)>t+u+3v$ expand once more. Subtract the integral (6) with the same multiplicity. The conditions on the fourth group are checked at the level one wants to **use**, rather than at the dummy variable of integration. The fallback and the limits of interior cells are as in the product calculation.

The subregions in [pieces.py](pieces.py) split the last indicator into $t<b$ and $t\ge b$. Integrating on each subregion as in [NUMERICS.md](NUMERICS.md) gives loss below 0.138832789 and saving above 0.050658547. Thus an upper price for the signed sum is

$$ T+0.138832789-0.050658547+10^{-10}. $$

All these are limits with fixed margins first. The use of $D$ in $T$ is a normalization for evaluating the loss, without a distribution estimate at the endpoint.

## 3. Apply the distribution argument to the two inputs

These are additional arguments to check. A theorem about primes in progressions cannot simply be applied to all shifted products.

**Prime starts.** Take $p\le x$ prime and the residue $-2$ on odd moduli. In [DISTRIBUTION.md](DISTRIBUTION.md), (7), replace the two prime variables by this single one. The modulus decomposition giving (10) is unchanged. For the starts retained in §1 one may work on dyadic intervals of scale $X\asymp p$, with $x/\log^4 x\ll X\le x$. The change from powers of $x$ to powers of $X$ costs $o(1)$ in the exponents. First shrink every splitting margin by a fixed fraction and keep the actual prime comparisons in the separate tests. Sum the remainders on these intervals before taking limits. The main terms on the union use $\pi(x)\sim x/\log x$.

Here are the details that differ from the two-prime case. Apply the rough Heath-Brown identity of that note once, with $k=3$ and the cutoff for the Möbius variables at the cube root of the upper endpoint. Use the same argument for prime powers, partial summation, log-thin cells and boundary strips. In the fixed-integer majorant (11) replace $z-2$ by $z+2$. If an intermediate variable is available, use Proposition 4.4 with residue $-2$ as in that note. Otherwise all Möbius variables are short. At most two variables exceed $X^{1/3+\delta}$ and at least one does. The case of two uses the same incomplete Kloosterman estimate with the changed sign. In the case of just one, remove its roughness condition by the same smooth-divisor expansion, retaining divisors up to $X^\delta$. For a fixed short product and retained divisor coprime to $d$, the count in one reduced class on an interval differs from the coprime average by $O(1)$ by splitting into full periods and a remainder. If coprimality fails both terms vanish. Summing costs at most $X^{5/8+12\delta+o(1)}$, including the at most five short variables and the smooth divisor. The discarded part is handled by (11)–(12). Both arguments give the required arbitrary logarithmic saving.

**Products in the correction.** Repeated factors among rough $m$ cost $O(x^{1-a}+\sqrt x)$ by summing the count of multiples of $q^2$ over $q\ge x^a$. The scores are bounded since there are at most eight factors. For a remaining negative pattern sort the prime factors of $m$ increasingly. Use boxes of ratio $1+(\log x)^{-4}$ meeting the indicated bands and product range, as for (2) in the product calculation. Keep whole boxes for an upper bound. Neighbouring boxes at a tie can be deleted at cost $o(H(x))$. Indeed, for each close pair $q\le r\le q(1+O((\log x)^{-4}))$ the number of possible $m$ is at most $x/(qr)$. Sum first over integer $r$, then over $x^a\le q\le\sqrt x$. This gives $O(x(\log x)^{-3}+x^{1-a})$. The same argument works with the slightly enlarged endpoints.

There are four to six variables in every contributing pattern for either row, and the smallest one lies below $x^{0.275+o(1)}$. To verify eligibility, all exponents lie in their closed bands in the limit and sum to one. This follows from the retained product range. The finite check in [patterns.py](patterns.py) includes every such pattern. Closed bands of zero volume are allowed. Patterns separated from the limiting simplex by a positive distance stay disjoint for all sufficiently close $c'$ and sufficiently large $x$. All boundary volumes converge by dominated convergence on the simplex since the factors are bounded away from zero.

Use the smallest prime as $n$ and combine the remaining prime indicators in $m'$ so the product is $nm'$. Its upper scale $X$ is the product of the upper endpoints. The dyadic $N$ for $n$ lies in the intermediate range of Proposition 4.4. The coefficient on $m'$ is bounded by the number of permutations of the factors. The one on $n$ is a prime indicator restricted to an interval and supported above the roughness cutoff. It satisfies Definition 4.3 by Siegel–Walfisz for small progression moduli and the trivial interval bound for larger ones. Excluding primes dividing an auxiliary integer $d'$ costs at most $\tau(d')$ terms. Thus the middle-variable argument applies directly with residue 2. No decomposition of these primes by the Heath-Brown identity is needed.

The coprime main term in (7) must be restored to the unrestricted one. For each fixed product and prime $q$ dividing it the cost is bounded by

$$\sum_{j\le X^{5/8},\ q\mid j} \frac{1}{\varphi(j)}
\le\frac{1}{q-1}\sum_{i\le X^{5/8}}\frac{1}{\varphi(i)}
\ll X^{-a+o(1)}.$$

There are at most six such primes and the weights for each fixed prefix length have absolute value at most one. This gives a power saving after summing over products. Summing the remainders over the polynomially many boxes in $\log x$ is harmless since the log saving is arbitrary. This gives the proposed use of (2), with $K=3.246034$, on the correction terms.

## 4. Numerical enclosures

**The correction volume.** Apply the prime number theorem in each box and put $y=\prod_{i=1}^j q_i$ and $t_i=\log q_i/\log y$. Then $t_j=1-\sum_{i<j}t_i$. The continuous prime measure is

$$
 \prod_{i=1}^j\frac{dq_i}{\log q_i}
 =\frac{dy}{\log y}\frac{\prod_{i<j}dt_i}{\prod_{i=1}^j t_i}.
$$

On this range $\log y/\log x\to1$ uniformly. Each band integral is divided by the factorial of the multiplicity in that band to impose order. Multiply these volumes by $R$ and sum to obtain $V$. The estimated cost is $KVH(x)$ to leading order. The [report](../evidence/count_trial.json) gives the individual enclosures in units of $10^{-20}$. There are 47 positive-volume terms in the first row and 45 in the second.

[Simplex integration](simplex.py) imposes upper endpoints by inclusion and exclusion. With denominator $D_0=100000$, let $\ell_i$ be the resulting lower numerators and put $r=D_0-\sum\ell_i$. For $r>0$ set $t_i=(\ell_i+r z_i)/D_0$, $\sum z_i=1$. The integrand including its Jacobian is $D_0r^{j-1}\prod_i(\ell_i+r z_i)^{-1}$. Use the geometric series with ratio $v_i=r(1-2z_i)/(2\ell_i+r)$. Multiply each reciprocal by $1-v_i^n$ to obtain a polynomial and divide the resulting integral by the products of $1\pm(r/(2\ell_i+r))^n$ for lower and upper bounds. Choose each $n$ so the corresponding power is at most $10^{-14}$. Monomials have integrals $\prod_i h_i!/(j-1+\sum_i h_i)!$ for exponents $h_i$. Convoluting the coefficients weighted by the factorials integrates without enumerating all monomials. Round outwards at every signed inclusion and exclusion.

**The lines.** [lines.py](lines.py) uses $s f(s)/(2e^\gamma)\ge\log(s-1)$ for $s>2$. For $3\le s\le5$, $s F(s)/(2e^\gamma)=1+I(s)$ with

$$I(s)=\int_3^s\frac{\log(t-2)}{t-1}\,dt
 =\sum_{i,j\ge0}\frac{2z^{2i+j+2}}{(2i+1)(2i+j+2)},\qquad z=\frac{s-3}{s-1}.$$

For $5<s\le5.1$ the additional contribution is at most $(s-5)^4/576$ by integrating $I(u-1)\le(u-4)^2/4$ twice with denominators at least 3 and 4. The series is bounded by keeping $i,j<50$ and adding geometric tails. In the double integrals use the primitive

$$\int_a^U\frac{2\,du}{u(\lambda-u)}
 =\frac{2}{\lambda}\log\frac{U(\lambda-a)}{a(\lambda-U)}.$$

In each of the two triangles below $c$, the actual index exceeds 3 only if $t+u<D-3a$. On this region $s<4$ and the missing contribution is at most $(D-5a)^4/(144a^5)$ for each integral by $I(s)\le(s-3)^2/4$ and symmetry of the enlarged triangle. Above $c$ the index is already below 3. The remaining integrals contain logarithms of affine functions divided by products of two affine functions. Bisect until all fractional deviations from midpoint values are below 0.2 in absolute value. Expand to degree 21. For fractional radius $\rho$ the absolute degree-$n$ coefficient of the normalized integrand is bounded by $(n+1)^2\rho^n$ times the maximum of the absolute midpoint logarithm and the number of logarithms. Sum the tail by bounding consecutive ratios. Midpoint logarithms use powers of two and the odd series for twice the inverse hyperbolic tangent with a geometric remainder.

## 5. Where the claim stops

Under the two estimates, the finite inequality yields $(S+KV)/5$ since the initial segment costs $o(H(x))$. The Lean transfer works even if the cuts depend on the tolerance and the size of the input, as long as both estimates use the same cuts. Replaying the numerical work establishes the arithmetic only. A report of a record would require validating the analytic use of the distribution inputs and checking the comparison against the literature.
