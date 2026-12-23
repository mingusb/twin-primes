# Further twofold corrections for the upper bound on actual twin primes

## Statement and scope

Let \(\pi_2(x)=\#\{p\le x:p,p+2\text{ prime}\}\) and \(H(x)=C_2 x/\log^2x\), with \(C_2=2\prod_{p>2}(1-1/(p-1)^2)\). This note uses the signed inequality in [K. Ibarra, *Four sieve bounds for Goldbach representations and twin primes*](https://doi.org/10.5281/zenodo.24545780), Proposition 8.2, §§9–10 and the notation of [J. D. Lichtman, §7](https://arxiv.org/pdf/2309.08522v1). Ibarra's document is a Zenodo preprint dated 26 November 2026. The local copy of [the PDF](https://zenodo.org/records/24545780/files/foursieve.pdf) has 24 pages and MD5 8d0189896254b59e4214732a4e25075b. Theorem D on page 23 gives 3.18703. This audit derives improvements to the upper coefficient. It does not prove infinitude.

In the notation of Ibarra, assume the following three inputs.

* The eight uncorrected integrals at the initial cuts have signed sum \(G\le 27.4829\), as quoted on p. 18 from [A. Pascadi, proof of Corollary 1.4](https://arxiv.org/pdf/2505.00653v2). The eight numbers in that proof are numerical values from Mathematica. Ibarra allows one unit in each last displayed place.
* The correction for the negative triples in those integrals satisfies \(Q_T>0.02495757\), Ibarra (9.7)–(9.8).
* The unsieved mass in (9.1) at the new cuts is \(M\le 0.195422655864\), Ibarra §10.1. We also give numbers conditional on the alternative input \(M\le0.195338893222\).

The script does not establish these three inputs or formalize analytic distribution theorems. It certifies the changes to the ledger. Granting these inputs and the standard sieve and distribution theorems used below, the resulting bound is
\[
 \limsup_{x\to\infty}\frac{\pi_2(x)}{H(x)} < 3.184625 .
\]
With the alternative mass it is \(<3.184571\). The originally proposed change to \(\Gamma_6\) alone gives \(<3.186442\) with the first mass, using Ibarra's prior prices.

Run the following from this directory, using only Python 3.10+ and its standard library.

~~~sh
python3 -B certify.py
(cd .. && python3 -B verify.py)
~~~

The second check covers the rectangular switched coefficient in [the previous note](../README.md). It has a simpler analytic justification for the products here, given below. All decimal endpoints used as bounds in these notes are rationals.

## Counting and signs

Write \(a=.12313,\ b=.163,\ \mu=.210,\ c=.211,\ T_0=.24589,\ T=.264,\ d=.275\) and \(e=.002\). The successive cutoffs at the end are \(x^a,x^b,x^c,x^T,x^d\). On the \(x^a\)-rough support, write \(A,B,C,D\) for the numbers of prime divisors of \(p+2\) in the four successive bands. Set \(k=A+B\). The signed weight is
\[
 U=4+\mathbf1_{A=0}-3k-2C-D+\binom{k}{2}+AC+(k-1)\mathbf1_{A>0}.
\]
The compensation is \(V=(-U)_+\), with both weights zero off that support. Thus \(5\pi_2(x)\le\sum_{p\le x}(U+V)(p+2)+O(x^d)\). The former 13 switched terms are discarded. In the Lean files, these two sums are precisely TwinBins.signed and TwinBins.payment. Counting distinct prime divisors instead of taking multiplicities makes a negligible difference. For any fixed \(\eta>0\) there are \(O(x^{1-\eta})\) integers \(\le x+2\) divisible by a square of a prime \(\ge x^\eta\), by summing the elementary square-divisibility bound. All numbers of assigned factors are bounded independently of \(x\).

Changing \(T_0\) to \(T\) reassigns primes between \(C,D\). The first eight terms change by a negative singleton and a positive pair. The latter has multiplicity \(A\) times the number of primes in \([x^{T_0},x^T)\). This is exactly PairBand.pairs in PairLedger.lean. Subtracting this count from the signed sum removes the entire positive part of the change. After this removal, the negative singleton can still be bounded separately by the direct lower sieve at cutoff \(x^a\). Writing its negative classical contribution as the net change minus the classical cost of the removed pair is an identity of main terms. This justifies the decomposition in OtherTerms without subtracting an upper bound from another upper bound.

Put
\[
 D(t)=\min((1+t)/2,1-3t/2),\qquad R_t=D(t)-t.
\]
For a direct sieve on a prescribed pair of primes with exponents \(t>u\), the residual level exponent is \(R=R_t-u\). The direct normalization used here is \(2H(x)\), so the upper integrand at cutoff \(x^z\), against \(dt\,du/(tu)\), is \(\mathcal F(R/z)/z\) for \(\mathcal F=F/(2e^\gamma)\). Write \(\mathcal f=f/(2e^\gamma)\). The delay equations give \(s\mathcal F(s)=1\) on \(1\le s\le3\), \(s\mathcal f(s)=\log(s-1)\) on \(2\le s\le4\). The classical upper cost of the new pair in these units is
\[
 P_6=\int_{T_0}^T\int_a^b\frac{du\,dt}{tu(R_t-u)} .
\]
For the negative singleton use \(2<R_t/a<4\). Its cost with the pair included is the negative of
\[
 C_{\rm cut}=\int_{T_0}^T\frac{\log((R_t-b)/b)}{tR_t}\,dt.
\]
Indeed the singleton saves \(\log(R_t/a-1)/(tR_t)\), and integrating the positive pair over \(u\) gives exactly the difference between these two logarithms divided by \(tR_t\). This is Ibarra (10.1). In units of \(H(x)\) the cost after removing the pair is \(-2(C_{\rm cut}+P_6)\). Ibarra retains \(J_2\) only over the original ranges. The \(G_2\) range shares some values of \(t\) with \(G_4\), but the weight includes both negative copies. The related corrections act on separate copies. Also \(G_2\) has \(u<a\), and the new \(G_6\) has \(u\ge a\). The exceptional \(G_5\) region has \(t\le c\). The separate corrections in \(Q_T\) involve \(t\le\mu\). The \(H_2^{\rm Wu}\) of Lichtman is outside the eight displayed \(G_n\), and is omitted here.

For the original rectangle in PairBand.lean, \( .34\le R_t\le .377055\) and \(1<(R_t-u)/a<2.3\). Lowering the cutoff to \(x^{R/2.3}\) raises the sieve argument to 2.3. The comment above the theorem added in that file originally had this direction reversed. Its mathematical inequalities have the correct direction. The additional prime has exponent \(\le R/2.3<R/2\), so all the square tests are strict. With \(h=.0175\), the saving is at least
\[
 h\frac{(T-T_0)(b-a)}{.008639}>.00146264611.
\]
Indeed \(u(R_t-u)\le b(R_t-b)\), and \(t(R_t-b)\) increases to .053 up to \(t=.25\) and decreases thereafter. Use \(b(.053)=.008639\). This verifies the lower minorant used by PairIntegral.lean.


## The positive pairs on the full region

The same twofold bound covers the contribution from \(G_4\) in the added strip. First undo the direct lower sieve there by a Buchstab step. For the sifted count with one prescribed prime of exponent \(t\), use
\[
 -S_t(a)=-S_t(.08)+\sum_{.08\le u<a}S_{t,u}(u),
\]
where arguments denote exponents and the sum is over primes. Keeping total level \(D(t)\), the classical main terms are unchanged by \(\frac{d}{dz}(\mathcal f(R_t/z)/z)=-\mathcal F((R_t-z)/z)/z^2\). All new corrections below have \(u\ge R_t/3.99>.08\) on this strip. On the older ranges the initial cutoff remains \(e\) as in Lichtman §7.1. Repeated factors may be discarded as above.

Exactly the following three integrals account for the indicated positive copies. This regroups Ibarra (9.3)–(9.4) after raising \(T_0\) to \(T\).

| outer range | upper endpoint \(b_*\) for \(u\) | sources |
|---|---|---|
| \([\mu,d]\) | \(a\) | \(G_2\) |
| \([\mu,c]\) | \(a\) | \(G_3\) |
| \([\mu,T]\) | \(b\) | \(G_4\) below \(a\), and \(G_8\) up to \(c\) or \(G_6\) above \(c\) for \(u\ge a\) |

Throughout, \(u<t,\ 2t<D(t),\ 2u<R_t\), since \(R_d=.3125,\ R_T=.34\). For \(u\le a\) the pair cutoff is \(x^u\), as it is for \(G_8\). For \(G_6\) it is \(x^a\). Use the variable \(v=R_t/u-1\). It is greater than 1 throughout. For \(u\ge a\) both possible actual arguments are at most \(R_\mu/a-1<2.3\), and above 1. For \(u<a\) the actual argument is \(v\). Thus the first row \(s_0=2.3\) applies for \(v\le s_0\). For all later rows the actual argument is exactly \(v\). Moreover for every row \(s\) used on a pair one has
\[
 \phi=\frac{1-t-u}{R_t-u}\ge 2+\frac{u}{R_t-u}=2+1/v\ge2+1/s .
 \tag{1}
\]
All pair and additional-prime prefixes satisfy the ordinary square tests \(2t<D,\ t+2u<D,\ t+u+2y<D\), since \(y\le R/s\) with \(s>2\) and \(R/s\le u\). The level comes from the **first** alternative in Pascadi Proposition 5.5. The restriction \(t\le1/4\) belongs to its separate three-exponent alternative. This distinction matters on \(t>1/4\). The residual linear sieve preserves the square tests by Pascadi Definition 5.1. Use total levels with a fixed small power deficit, then pass to the limit. One may first take compact subboxes with strict margins at every comparison, using a slightly smaller level in making the auxiliary cutoffs. Shrink the boxes and remove the margins after the asymptotic estimates. On unassigned boundary boxes keep the classical estimates. The excluded discontinuity sets have zero volume. For the direct terms this is the ordinary prefix distribution argument of Ibarra §9.2 with Pascadi Theorem 5.4, or the signed coefficient justification below.

For step values \(h_i\) with right endpoints \(s_i\), starting at \(s_0=2.3\) and ending below 3, the saving in units of \(2H(x)\) on a row of the outer table is
\[
 {\cal J}(l,h;b_*)=
 \int_l^h\frac{h_0\log\!\left(\frac{2.3b_*}{R_t-b_*}\right)
 +\sum_{i=1}^{m} h_i\log(s_i/s_{i-1})}{tR_t}\,dt .
 \tag{2}
\]
This uses \(du/[u(R_t-u)]=-dv/(R_tv)\). Each lower endpoint \(R_t/b_*-1\) lies between 1 and 2.3. Larger \(v\) beyond the last row receives zero credit. Denote the sum of the three integrals by \(J\). With the original seven Ibarra rows, the added strip alone gives \({\cal J}(T_0,T;b)>.002621515155\). This includes the \(\Gamma_6\)-only saving. Using (2) for the full ranges replaces \(J_2\) and every correction on the strip.

## Distribution for the switched products

Use \(K_*=3.246034\) per unit of unsieved mass in units of \(H(x)\). Here is a transfer from the sieve computation of [the previous note, (2)–(6)](../README.md) and [its distribution argument](../DISTRIBUTION.md). The switched products in this application are easier to treat than two long primes. No reduction of the product variables by the Heath-Brown identity is needed.

Take a fixed number \(k\ge3\) of labelled prime factors \(p_i\ge x^\eta\) for fixed \(\eta>0\), product \(m=\prod_i p_i\le x+2\), with bounded nonnegative multiplicity on finitely many regions cut out by linear inequalities between their exponent coordinates. Their boundaries on the limiting simplex have measure zero, apart from the total product cutoff. For admissible regions here there is an unsieved mass \(\mathcal M x/\log x+o(x/\log x)\). Then
\[
 \sum_{\substack{m\text{ in this family}\\m-2\text{ prime}}}1
 \le (K_*\mathcal M+o(1))H(x)
 \tag{3}
\]
with the prescribed multiplicities.

Discard \(m\le x/\log^4 x\) at cost \(O(x/\log^4 x)\), since \(k\) is bounded and the factors are prime. Use disjoint rectangular cells of multiplicative ratio \(1+\log^{-4}x\) in each prime. Keep the whole cell if it meets the region. Let \(X\) be the product of the upper endpoints. Then \(x/\log^4 x\ll X\ll x\), \(\log X\sim\log x\), and there are \(O_\eta((\log x)^{5k})\) cells. The prime number theorem with classical error gives relative \(o(1)\) uniformly on these individual prime intervals. The total mass after enlargement is at most \((\mathcal M+o(1))x/\log x\). Indeed using the product and \(k-1\) independent normalized log coordinates gives slice density \(\prod_{i=1}^k t_i^{-1}\) on \(\sum t_i=1\), where \(t_i=\log p_i/\log m\). This follows by writing the density as \(\prod_i dp_i/\log p_i\) and changing variables to \(m,t_1,\ldots,t_{k-1}\), whose Jacobian gives \(dm/\log m\) times the slice density. The discrete product cutoff increases by \(1+O_k(\log^{-4}x)\), and the other faces move by \(o(1)\) on this limiting simplex. The density is bounded there since all \(t_i\) have a fixed positive lower bound. This also explains the factorials in (9.1) for unlabelled factors. Repeated factors make a power-saving contribution.

For each such box use the sieve on \(m-2\) of the previous note, with the same initial cutoff .002, final cutoff tending up to .2, and the coefficients of prefixes of zero through four primes described there. Its verified numerical parts are \(K_0<3.265636119\), fourth saving \(>.0196025416\), and initial error \(<10^{-12}\). It remains to justify exactly the distribution and coprimality replacements for this box.

Choose a prime interval of smallest upper endpoint as the variable \(n\). Its dyadic length parameter \(N\) satisfies \(X^{2\delta}\le N\le X^{1/3+\delta}\) for every sufficiently small fixed \(\delta\) and all large \(X\). Each prime in this interval is \(\gg X^{\eta/2}\). The other product, denoted \(m'\), has a coefficient bounded by \((k-1)!\). Dyadically split on \(m'\) and \(n\), so \(MN\asymp X\). The prime indicator of the selected interval satisfies Pascadi Definition 4.3. For moduli up to a fixed high log power this follows by differencing the prime number theorem in progressions in the Siegel–Walfisz range. For larger moduli use integer counting in one progression and \(\varphi(q)\gg q^{1/2}\). A restriction \((n,d')=1\) costs \(O(\tau(d'))\) since \(n\) is prime. Its roughness is stronger than required in Proposition 4.4.

The entire modulus argument of [DISTRIBUTION.md](../DISTRIBUTION.md), through the section on separating coefficients and estimate (11), applies with this \(N\). In detail, the ordinary upper support at the first three prefixes fits Pascadi Proposition 5.2 at level \(<3/5\). The active triples and fourth fallback use Proposition 5.5, and the raised fourth levels use the greedy splitting in Lemma 5.7. For the **actual signed weights**, group consecutive small prime factors into blocks of product between \(X^\kappa\) and \(X^{2\kappa}\) except possibly the last. Use \(\kappa<\delta/1000\) and retain larger primes individually. On each nonempty dyadic pattern, take a genuine witness for the modulus splitting. Keeping the designated large primes in their factors, round the two cumulative small-product thresholds of that witness upwards to block boundaries. This increases each of the three factors by at most \(X^{2\kappa}\), and dyadic variation costs at most another \(X^\kappa\) for \(X\) sufficiently large. The order, cutoff and parity-dependent Rosser tests separate by the finite Fourier expansions in that note with total absolute cost \((\log X)^{O_\kappa(1)}\). This step is needed because a splitting of individual moduli does not itself give a convolution of coefficients. Truncate any divisor-bounded modulus coefficients at high log powers by (11) and rescale to 1-bounded sequences. The slack in the factorization absorbs the losses, giving (4.15). Pascadi Proposition 4.4 at fixed residue 2 then gives \(O_A(X/\log^A X)\) with any required log power. The constants may depend on the fixed grid and \(\eta\). This absorbs the number of outer boxes and all dyadic and Fourier costs before taking any grid limits.

For the direct prime version of the prefix estimates, use residue \(-2\) and the prime reduction of Pascadi's proof of Theorem 5.4. The same separation of the actual ordinary residual weights is available for each Type II length as just described. In that argument all prescribed primes precede the residual ones, including the extra prescribed prime in the lower sieve of the twofold correction. Auxiliary cutoffs can be held fixed on sufficiently small boxes using upper and lower endpoints with the appropriate directions of monotonicity.


One difference from the original two-long-prime argument is important. A prime factor of a switched product can now lie below \(X^{.2}\). The comparison in Proposition 4.4 uses \(\mathbf1_{(m,q)=1}/\varphi(q)\) rather than \(1/\varphi(q)\). For each fixed \(m\), the absolute cost of changing the main term in any signed block of prefixes is bounded by
\[
 \sum_{p\mid m}\sum_{\substack{q\le X^{5/8}\\p\mid q}}\frac{1}{\varphi(q)}
 \ \le\ \sum_{p\mid m}\frac{1}{p-1}\sum_{r\le X^{5/8}}\frac1{\varphi(r)}
 \ \ll_\eta X^{-\eta/2}\log^2 X.
\]
Here \(\varphi(pr)\ge(p-1)\varphi(r)\) and \(r/\varphi(r)\le\tau(r)\). Use this on the original signed block, before separating coefficients. Each modulus has a unique ordered prefix and the weight is bounded by 1, apart from boundedly many copies on fixed grid pieces. This cost is negligible on every box, even after summing. The ordinary local product and the integrals of the earlier note therefore remain valid. This proves (3).

For \(M\), every count vector with positive compensation in Proposition 8.2 has at least three counted factors and all factors exceed \(x^a\). The compensation is constant on these vectors. Thus (3) gives the upper cost \(K_*M\) in units of \(H(x)\) including the cases in (9.1) with no additional factor. For the exceptional pairs discussed below, \(t+u\le .422\), so a product comparable to \(x\) also needs at least three prime factors, all at least \(x^a\). For the switched correction in (2), the pair has at least three more prescribed factors with exponents between \(R/r\) and \(R/s\). Here \(R\ge .177\) and \(r\le4\), so even \(\eta=.04\) suffices. Any residual factors are above the second of these three. The condition on residual factors, orders, and all cut comparisons are piecewise linear in prime log coordinates. Summing over the possible bounded number of residual primes is therefore allowed by (3). Small products or complementary primes omitted in these reductions contribute \(o(H(x))\).

For comparison, [Zhu, §10.3, (10.3)](https://doi.org/10.5281/zenodo.24690767) gives a proposed upper price \(K_{155}<3.236490786324\) for excluded pairs. On p. 40 the proof of the three savings and the computation of the compact integral are explicitly deferred. That paper retains distinct prices for its triple and twofold charges. None of its deferred estimates is needed in (3).

## Twofold improvement and its numerical verification

For a row \(s,r\), use the smaller and larger cutoff exponents \(R/r,R/s\). The latter is at most the original cutoff. On the support of the smaller cutoff, if \(k\) primes lie in the band then \(2-k+(k-2)_+\) majorizes twice the indicator of zero such primes. Charge \((k-2)_+\) by prescribing the first two in increasing order and any one further prime in the band, with all remaining factors at least the second. The \(2-k\) terms use the upper sieve without an added prime and the lower sieve with one added prime at the same total level, exactly as in Ibarra Lemma 5.1. The numerical checks include
\[
 2<s<3,\qquad 3\le r\le4,\qquad r(1-1/s)\ge2.
\]
The direct upper and lower terms use \(r\mathcal F(r)=1+\int_2^{r-1}\log(w-1)\,dw/w\) and \(z\mathcal f(z)=\log(z-1)\) for \(r(1-1/s)\le z\le r-1\).

For the switched term write \(R\alpha,R\beta,R\chi\) for the three selected exponents, with \(1/r<\alpha<\beta<\chi<1/s\). The usual Buchstab density for the remaining \((x^{R\beta})\)-rough factor is \(\omega(q)/(R\beta)\), with \(q=(\phi-\alpha-\beta-\chi)/\beta\). This follows also by grouping the residual prime-product slice integrals by their least prime, the delay equation for \(\omega\). The residual factor cannot be 1 for a product comparable to \(x\), by the fixed slack in \(\phi>3/s\). By (1), \(q\ge s\phi-3\ge2s-2>2\). We can thus replace the upper bound in the last integral of Ibarra (5.1) by
\[
 c_0=.567144.
\]
To see this, on \(2\le q\le3\) use the tangent line to \(\log(q-1)\) at \(q-1=1/c_0\). Then \(1+\log(q-1)\le c_0(q-1)-\log c_0\le c_0 q\) since \(-\log c_0<c_0\). This bounds \(q\omega(q)\), and the delay equation propagates the bound on each successive unit interval.

Integrating the \(\alpha,\chi\) variables gives \(\log(r\beta)\log(1/(s\beta))\). The unsieved mass in units of \(x/\log x\) thus has density at most
\[
 \frac{c_0}{R}\int_{1/r}^{1/s}
       \log(r\beta)\log(1/(s\beta))\frac{d\beta}{\beta^2}
\]
against \(dt\,du/(tu)\). The coefficient \(K_*\) from (3) is measured against \(H(x)\) per unit of mass. Ibarra's Lemma 5.1 measures its coefficient \(K\) against \(H(x)/2\), so here \(K=2K_*=6.492068\). In units of \(2H(x)\) the coefficient after dividing the pointwise twofold inequality by 2 is \(K_*/4=K/8\). In particular there is no further factor \(e^{-\gamma}\) on \(K_*\).

The integral in \(\beta\) equals \((r+s)\log(r/s)-2(r-s)\), by substituting \(1/\beta\). In Ibarra's second integral set \(z=rw\). It follows that a lower bound on the saving coefficient \(h(s)\) can be obtained by rounding the following down.
\[
 -\int_2^{r-1}\frac{\log(z-1)}z\,dz
 +\frac12\int_{r(1-1/s)}^{r-1}\log(z-1)\left(\frac1z+\frac1{r-z}\right)\,dz
 -\frac{K c_0}8\big((r+s)\log(r/s)-2(r-s)\big).
 \tag{4}
\]
The saving against \(dt\,du/(tu)\) is \(h(s)/R\). This derivation uses only a sharpening of the Buchstab majorant in the proof of Lemma 5.1. The full table has 70 rows \(s=2.30,2.31,\ldots,2.99\). The integer list ROWS in certify.py supplies the corresponding \(10^4r\). No optimization assertion is needed. Every row passes the displayed tests and is positive. The first gives \(h(2.30)>.018194317927\).

To verify all seven **original** rows with \(\phi_0=2,\ K=6.54\), the script separately evaluates (4) at \(c_0=4/7\), with an extra penalty for the maximum in Ibarra (5.1). The excess above \(4/7\) can occur only for \(\beta>u_0=4(2-1/s)/15\). Only \(s=2.3\) has \(u_0<1/s\) and here \(u_0\ge1/r\). The excess integral before multiplying by \(K/8\) is at most
\[
 ((2s-3)^{-1}-4/7)\log(r/s)\log(1/(su_0))(1/s-u_0)/u_0^2 .
\]
This check is independent of the new distribution price and (1).

In (4) the two integration intervals have length at most 1. On them \(2\le z\le3,\ r-z\ge1\), and the first two derivatives and absolute value of \(\log(z-1)\) are at most 1 in magnitude. The absolute second derivatives of the two integrands before the factor \(1/2\) are bounded by 2 and 7 respectively. Composite midpoint with \(n=1024\) intervals has combined error at most \(6/(24n^2)\), subtracted explicitly. For \(1\le x\le2\) all logs use the positive series for \(2\operatorname{atanh}((x-1)/(x+1))\), rounding each of 22 terms outwards at scale \(10^{20}\). The tail is at most \(9/(4\cdot45\cdot3^{45})<10^{-20}\). For \(2<x\le4\) split off \(\log 2\). In (2) use 4096 equal outer intervals per range. At a cell \([l,h]\), use \(R_l\) in the logarithm and \(hR_l\) in the denominator, since \(R\) decreases. For \(C_{\rm cut}\) use 16384 intervals and \(R_h\) in the logarithm. This gives
\[
 J>.011520875031,\qquad C_{\rm cut}>.038431275813.
\]


## Exceptional pairs and final ledger

On Ibarra's exceptional \(G_5\) region \( .2\le t\le c,\ R_t/2\le u\le t\), the upper argument \( (R_t-u)/a\) lies in \([1,3]\). Thus the formal classical cost in units of \(H(x)\) per \(dt\,du/(tu)\) is \(2/(R_t-u)\). The actual count is bounded by (3) with cost \(K_*\omega((1-t-u)/a)/a\). The Buchstab argument is between 4 and 5 there. A direct interval recurrence gives \(\omega(q)\le c_1=.5616\) on the whole interval \([4,5]\). For integer \(n=32768\), bound \(\omega\) on \([i/n,(i+1)/n]\) by \(b_i=n/i\) for \(n\le i<2n\), and subsequently by
\[
 b_i=\frac{n+\sum_{j=n}^{i-n} b_j}{i},
\]
with upward rounding. This is immediate from \(q\omega(q)=1+\int_1^{q-1}\omega(v)\,dv\) for \(q\ge2\). The computed bound has \(b_i<c_1\) from \(4n\) to \(5n-1\). Since \(K_*c_1/a>2/(R_c-c)\), the replacement excess is positive throughout. Integrating first in \(u\), an upper bound on \(L_T/e^\gamma\) in (9.2) with these replacements is
\[
 E=\int_{.2}^{c}\left(\frac{K_*c_1}{a}\log\frac{2t}{R_t}
         -\frac{2}{R_t}\log\frac{t}{R_t-t}\right)\frac{dt}t
   < .008058506984.
\]
Both positive expressions inside the difference increase. The script uses 8192 equal cells, the right and left endpoints respectively, and the left endpoint for the outside divisor.

Finally use the unchanged treatment of auxiliary cutoffs in the proof of Ibarra's Theorem C. Its error after division by 5 is less than \(10^{-10}\). The new \(G_4\) extraction uses level \(D(t)\) throughout and makes no approximation at its auxiliary cutoff. The final bound is
\[
 \frac{G/e^\gamma+E+K_*M}{5}
   -\frac25\big(Q_T+C_{\rm cut}+J\big)+10^{-10}.
 \tag{5}
\]
The script uses \(e^\gamma>1.78107241798\), with \(\gamma>H_n-\log n-1/(2n)\) at \(n=2^{17}\) and 17 positive Taylor terms for the exponential. Here \(H_n\) is the harmonic number. The lower bound for \(\gamma\) follows by integrating \(1/t\) below its trapezoids on every \([j,j+1]\), \(j\ge n\). With Ibarra's mass this gives the strict endpoint 3.184624498422. With the smaller alternative mass it gives 3.184570119145.

For the following independent checks retain the coarser denominator \(1.78107212\). The first three lines use the original \(L_T<.016609302,\ C_{\rm cut}>.038429937,\ J_2>.008069424\) and price \(5.81637/e^\gamma\), with the indicated changes to \(J_2\) only.

| Changes to Ibarra | \(M=.195422655864\) | \(M=.195338893222\) |
|---|---:|---:|
| original with coarser denominator | 3.187026461412 | 3.186971753406 |
| add only the \(\Gamma_6\) rectangle | 3.186441402968 | 3.186386694962 |
| add the combined strip with original rows | 3.185977855350 | 3.185923147344 |
| replace \(J_2\) by full \(J\) and use \(K_*\) for \(M\) | 3.184878939205 | 3.184824559928 |
| also update \(E\) and \(C_{\rm cut}\) | 3.184625014739 | 3.184570635463 |

The coarsely rounded denominator alone does not reproduce Ibarra's printed 3.187026454. It is sufficient for both proposed Lean endpoints, 3.186442 and 3.186387. Every row keeps the signed and compensating weights at exactly the same cuts.
