# Analytic arguments for the three sieve estimates

[Result and status](chen.md) · [Finite sieve in Lean](ChenSieve.lean) · [Exact grid sums](ChenGrid.lean)

The [close-product bound](close/Strip/Theorem.lean) has a full Lean proof. The [checked three-factor cap](close/Strip/TripleSeries.lean) is 0.304805786602 in forecast units. The [survivor proof](close/Strip/SurvivorBound.lean) retains the signed error on the larger moduli. The stronger numerical targets below still need proof. In particular the survivor argument uses a recent preprint and a change to its application. The proposed inequalities concern coarse factor counts. They give no cancellation between primes and products of two primes.

## Normalization and sieve conventions

Put $Y=2X$, $L=\log Y$, $a=3/11$ and

$$
C_2=\prod_{\ell>2\ {\rm prime}}\left(1-\frac1{(\ell-1)^2}\right),\qquad
M=\frac{2C_2 X}{\log^2 X}\sim\frac{C_2 Y}{L^2}.
$$

In each application the forbidden class is one reduced residue modulo every odd prime used. Mertens' product theorem gives

$$
V(z)=\prod_{2<\ell<z}\left(1-\frac1{\ell-1}\right)
  \sim\frac{2C_2 e^{-\gamma}}{\log z} .
$$

Here and below a product over $\ell$ runs over primes. Indeed, dividing each factor by $1-1/\ell$ leaves the corresponding factor of $C_2$. The missing prime 2 contributes the factor 2.

For the upper sieve on independent prime variables, take the product of the variables minus 2 as the integer being sifted. For a product box of mass $B$, an upper sieve at level $D=Y^\alpha$ and $z=D^{1/3}$ has main term at most

$$
(1+o(1))B V(z)\frac{2e^\gamma}{3}\sim\frac{4C_2 B}{\alpha L}.
$$

This follows from [Wu, Lemma 2.2 and (2.6)](https://arxiv.org/pdf/0705.1652#page=6). Here $w(\ell)=\ell/(\ell-1)$ for odd $\ell$ and the dimension-one condition follows from the displayed product with its usual Mertens error. Take the sieve accuracy fixed first, then let it tend to zero. Every product prime in the boxes below is greater than $z$. Consequently the mean for a divisor $d\mid\prod_{2<\ell<z}\ell$ is exactly $B/\varphi(d)$. The error is the difference between the actual residue count and this mean. Main terms alone are insufficient. We bound the error separately below.

**Mass of the boxes.** Use independent prime intervals of successive endpoint ratio $1+\rho$ with $\rho>0$ fixed. Keep every box meeting the required product range and exponent region. These outer covers cost $O_\rho(L^3)$ boxes at most. In a fixed compact positive exponent range the prime number theorem gives each prime sum as its logarithmic integral with a uniform relative error tending to zero. For a fixed first prime $q$, the interval for the last variable in a pair has length $X/q$. For two fixed primes $q,r$ in a triple the length is $X/(qr)$. Summing the reciprocals of the free primes by partial summation, the two mass elements in units $X/L$ are

$$
\frac{dt}{t(1-t)},\qquad \frac{dt\,du}{tu(1-t-u)}.
$$

Here $t=\log q/L$, $u=\log r/L$. The logarithm of the last variable divided by $L$ differs from the remaining exponent by $O(1/L)$. Enlarging the product endpoints by a factor $(1+\rho)^3$ costs $O(\rho)$ in the limit. The ordered regions have boundary of area zero, so the boundary boxes contribute vanishing mass as the mesh shrinks. The additive translation by 2 changes the product endpoints by $O(1)$. Repeated prime factors contribute $O(Y\sum_{m\ge X^a}m^{-2})=o(M)$. Order the factors before covering so there is no extra factorial. First let $Y$ increase, then shrink $\rho$. Combining with the sieve main term above multiplies each mass element by $2/\alpha$ in units of $M$.

## Close factors

[The checked proof](close/README.md) uses a Selberg square and a distribution theorem for moving endpoints instead of the argument below. It proves the same limiting coefficient and the sharper numerical rounding $0.08000267$.

Write $p+2=qr$, $q\le r$, with $q^{101}\ge r^{99}$. Then $q^{200}\ge(p+2)^{99}$. It suffices to take $X^{99/200}\le q\le\sqrt{Y+2}$ and $X+2<qr\le Y+2$, allowing even $q>r$ in the outer cover. This avoids any uniformity assumption at equal factors.

Here is a direct error estimate at every fixed $\alpha<1/2$. It is the elementary two-prime case of the distribution principle discussed in [Goldston, Graham, Pintz and Yıldırım, Lemma 2](https://arxiv.org/pdf/math/0609615#page=9). We spell it out because the ranges of the two primes matter.

In a box let the prime scales be $Q,R$, with $QR\asymp Y$, $Q,R\le Y^{0.51}$ and both $\ge Y^{0.49}$ for large $Y$. Write $A(\chi), B(\chi)$ for the two character sums over the prime intervals. By character orthogonality and the triangle inequality, the sum of absolute errors over the sieve moduli $d\le D$ is at most

$$
\sum_d\frac{1}{\varphi(d)}\sum_{\chi\bmod d,\ \chi\ne\chi_0}|A(\chi)B(\chi)|.
$$

Every prime in the box exceeds every prime dividing $d$, so passage to the primitive inducing character leaves both sums unchanged. For a fixed conductor $k$, summing $1/\varphi(d)$ over its multiples costs $O(\log Y/\varphi(k))$ by $\varphi(km)\ge\varphi(k)\varphi(m)$ and $\sum_{m\le D}1/\varphi(m)\ll\log(2D)$. The latter follows from $m/\varphi(m)=\sum_{e\mid m}\mu^2(e)/\varphi(e)$.

For $1<k\le L^J$, Siegel–Walfisz gives any fixed logarithmic saving on each prime interval after partial summation, enough for the polynomial in $L$ incurred by counting characters. For $K<k\le2K$ above this threshold, Cauchy–Schwarz and the [multiplicative large sieve, Theorem 18.2](https://kskedlaya.org/ant/chapter-18.html) bound this part by

$$
\ll \frac{L}{K}\sqrt{(Q+K^2)(R+K^2)QR}
\ll L\left(\frac YK+\sqrt{YQ}+\sqrt{YR}+K\sqrt Y\right).
$$

The last three terms save a power since $K\le Y^\alpha$ and $\alpha<1/2$. Choose $J$ large enough to absorb the number of conductor ranges, boxes and the requested logarithmic saving. This handles the order-one sieve remainders in Wu's lemma in absolute value.

The small factor ranges in the limit from $99/200$ to $1/2$. Sending $\alpha\uparrow1/2$ gives

$$
\limsup_{X\to\infty}\frac{N(X)}{M}
 \le 4\int_{99/200}^{1/2}\frac{dt}{t(1-t)}
 =4\log(101/99)<0.08000267.
$$

This proof uses one sieve on each box, including the central strip. [ChenLocal](ChenLocal.lean) also gives the limiting algebra for a split into an interior and a shrinking edge if separate estimates are available.

## Three factors

For a triple let $a\le t\le u\le v=1-t-u$ and put

$$
d(w)=\min(1-w,(2+3w)/5),\qquad d_*=\max_{w\in\{t,u,v\}}d(w).
$$

Choose one prime of exponent $w$ attaining this maximum, as in [Ibarra, Section 7.4](https://doi.org/10.5281/zenodo.24545780). It has $w\le 5/11<1/2$ and $d_*-w$ is bounded away from zero. Group the other two primes by their product, with multiplicity at most two. The coefficient of the single prime satisfies the Siegel–Walfisz condition by the prime theorem in progressions for logarithmic moduli. Restriction to integers coprime to an auxiliary integer removes only its prime divisors in that interval. Their number is bounded by its divisor count, and the change in the mean is bounded the same way.

Apply [Pascadi, Proposition 4.4, (4.15)](https://arxiv.org/pdf/2505.00653v2#page=20) at residue $+2$. For small fixed $\epsilon>0$ take the two well-factorable capacities at exponents $w-2\epsilon$ and $d_*-w-48\epsilon$, with the third factor 1. At total level $\alpha=d_*-50\epsilon$ the critical exponents are

$$
w+d_*-48\epsilon\le 1-48\epsilon,\qquad
  5d_*-3w-240\epsilon\le 2-240\epsilon.
$$

This leaves room for the dyadic endpoints and the losses in (4.15). [Local.box](ChenLocal.lean) checks the inequalities. The single prime lies above Pascadi's roughness threshold. The coefficients of the other product and of the sieve factors are bounded after dividing out the fixed multiplicity. Dyadic subdivision costs only powers of $L$.

**Restriction to sieve moduli.** Wu supplies well-factorable coefficients of order one. The condition that all prime factors be odd and below $z$ is a completely multiplicative mask, so it can be applied to each convolution factor. For squarefreeness expand $\mu^2(d)=\sum_{k^2\mid d}\mu(k)$. For $k>L^J$ the total error is $O(YL^C\sum_{k>L^J}k^{-2})$. Indeed each product has bounded multiplicity, a single progression has $O(Y/d+1)$ possible products, and $1/\varphi(d)\ll L/d$. For $k\le L^J$ impose each condition $v_\ell(d)\ge 2v_\ell(k)$ by subtracting the excluded valuations. Each single valuation indicator on $d\le D$ is an average of completely multiplicative phases by Fourier inversion modulo an integer larger than $\log_2 D$. The coefficient norm costs at most $\tau(k^2)$. Pascadi applies to each masked convolution with a saving chosen to absorb these powers of $L$. This is why the sign of the sieve weight is retained in [ChenSieve](ChenSieve.lean).

It follows, taking the power loss to zero after the limit in $Y$, that

$$
\limsup_{X\to\infty}\frac{D(X)}{M}
 \le \iint_{a\le t\le u\le1-t-u}\frac{2\,dt\,du}{tuv\,d_*}.
$$

To bound this integral, split at $v=3/8$ and $5t+2u=2$. In order on the five triangles in [Price.tiles](QuarterCosts.lean), the maximizing levels are $(2+3v)/5$ on the first two, $1-v$ on the next two and $(2+3u)/5$ on the last. This follows by comparing the two linear pieces of $d$. Below $v=3/8$ the largest exponent wins. Above that line, $u\le3/8$ and the comparison reduces to $1-v\ge(2+3u)/5$. The vertices in each piece are exactly the intersections of its boundary lines, with the two quadrilaterals each cut by a diagonal.

On each triangle the denominator is a product of four positive affine functions. Its reciprocal is convex by the convexity of minus the logarithm, or by [Products.vertices](ChenProducts.lean). The integrand is at most its affine interpolant. Each barycentric coordinate has integral one third of the triangle's area. Thus the sum of area times mean vertex value is an upper bound. [ChenCoverage](ChenCoverage.lean) proves the integral comparison. [ChenCosts.triple_upper](ChenCosts.lean) checks the exact rational sum is less than $0.252633$.


## Survivors

This is the part requiring a transfer from [Ratliff, *Rough Chen pairs with exponent 0.300816*, Sections 2–5](https://doi.org/10.5281/zenodo.24441524). The preprint's final theorem is about $p-2$ at another cutoff. It would be incorrect to substitute that theorem for the desired statement. The following argument uses its intermediate signed sieve lemmas. We rely on those lemmas as external mathematical results and have not independently formalized them.

**Positive shift.** Use the sequence $p+2$ for $Y/2<p\le Y$. For every odd modulus $d$ the remainder in the prime sum is now the discrepancy of the residue $-2$ instead of $+2$. The density $1/\varphi(d)$ is unchanged. In the preprint's notation the level $4/7$ baseline uses (2.3), the [Bombieri–Friedlander–Iwaniec theorem as stated by Maynard, Theorem A](https://arxiv.org/pdf/2006.07088#page=2). Both it and Ratliff's Lemma 3.4 quantify over a fixed nonzero residue. The convolution input is [Pascadi, Proposition 4.4](https://arxiv.org/pdf/2505.00653v2#page=20), with the same freedom. All divisor polynomials are supported on odd moduli. The squarefree extension error in Lemma 2.4 only uses bounded multiplicity and a size bound of order $Y$, both unchanged. The pointwise comparisons in Lemmas 4.2 and 5.2 concern odd integers. The factorization conditions of [Pascadi, Proposition 5.5](https://arxiv.org/pdf/2505.00653v2#page=28) involve the prime exponents of the moduli, independently of the residue. These are the places where the choice of shift enters the argument.

**Cutoff.** Sieve first at $Y^{1/7}$. Then subtract by the least prime factor $Y^t$ up to $Y^a$, using (4.1). The argument for (4.3) works up to any fixed $a<2/7$. In fact $L_0(t)=\min((1+t)/2,1-3t/2)$ has $L_0(t)-2t>0$ throughout the range in use. For $t>1/4$ only the first clause of Pascadi's Proposition 5.5 is needed. Every modified quotient cell used below is inside $1/7<t<1/4$, so truncating the ordinary upper sum at $3/11$ keeps all these cells. In Lemma 4.2 this simply deletes the corresponding unmodified outer cells. A boundary at that endpoint has zero limiting mass. The filters in Lean use strict comparisons at $(Y+2)^{1/7}$ and $(Y+2)^a$. Changing an endpoint $Y^c$ to $(Y+2)^c$ for $c=1/7,a$ costs at most a bounded number of possible least factors, hence $O(Y^{1-c})=o(M)$ candidates.

**Main terms.** In units of $M$ the uncorrected initial lower sieve gives $(7/2)\log3$ from the lower linear sieve at parameter 4. The uncorrected cost of the subtraction is
$$
\int_{1/7}^{1/4}\frac{4\,dt}{t(1-t)}
 +\int_{1/4}^{3/11}\frac{4\,dt}{t(2-5t)}
 =4\log 2+2\log(9/7).
$$
These terms have opposite signs. The two improvements to them have the same sign. One raises the initial lower estimate and one reduces the upper estimate being subtracted. Use the signed realization of Lemmas 4.2, 5.2 and 5.3 and the evaluation in (4.14) and (5.4). In particular, the replacement is inside a signed Buchstab expansion. No pointwise ordering of two different upper sieve weights is needed.

### Independent lower sums

Write $\theta(s)=\min((1+s)/2,1-3s/2)$ and $\mathcal F=e^{-\gamma}F$ for the normalized linear sieve function. Both corrections have the form
$$
\iiint \frac{\mathcal F(e/v)-\mathcal F((e+d)/v)}
                   {t u v^2}\,dt\,du\,dv.
$$
For the quotient integral, change from relative coordinates in (4.14) to actual prime exponents. The factor $R^2$ in the Jacobian cancels the two extra powers of $R$ in $u v^2$. The integral is nonnegative wherever $d\ge0$.

* **Initial correction.** On $0<v<u<t<1/7$, set $e=4/7-t-u-v$. Select either $\theta(t+u)$ or $\theta(t+u+v)$ as an upper limit on the improved level $4/7+d$. These are the two prefix subsets in Ratliff's Proposition 5.1. Neither skips an earlier prime, so (5.1) has no outstanding gate. The initial square-prefix conditions hold since $t+u+2v<4/7$.
* **Quotient correction.** On $1/7<t<1/4$, set $R=(1-t)/2$, $0<v<u<R/3$ and $e=R-u-v$. Use any of the five permitted branches of Ratliff's Appendix A.1 for the increase $d$ over $(1+t)/2$. These are $\theta(t+u)$, $\theta(t+u+v)$, $\min((5-3v)/8,1-2u)$, $\theta(t+v)$ and $\theta(u+v)$, each less the baseline. The fourth level must exceed $t+2u+v$ and the fifth must exceed $2t+u+v$. The last two tests must hold for both affine branches of the respective minimum. The code checks the strict gates at the worst corner of the cube.

For a grid of denominator $Q=896$, take cubes with lower corner $(i,j,k)/Q$ and side $1/Q$ lying in the indicated chambers, allowing boundary faces in their closure. On each cube take the maximum of zero and the admitted lower increments. The lower increment for an affine branch is its minimum on the cube. For a minimum of two branches take the smaller of the two lower increments. For the initial correction use the two prefix choices only. This chooses a single safe increment throughout the cube. Boundary faces can be deleted, then each of the finitely many retained cells shrunk into its interior. Lower the chosen levels by a further arbitrarily small amount when a source theorem requires strict slack. The integrands are bounded on the retained cells. These operations cost arbitrarily little in the limiting integral. No cell at $v=0$ contributes.

**Lower rounding.** On $s\ge1$ a nonincreasing lower bound $g(s)$ for $-\mathcal F'(s)$ is $2/s^2$ through 3, then $1/8$ through $13/4$, then $1/16$ through $7/2$, then zero. To verify this, below 3 use the exact formula. On the next two intervals the sieve equations give
$$
-\mathcal F'(s)=\frac{\mathcal F(s)-2\log(s-2)/(s-1)}s,\qquad
 \mathcal F(s)\ge 2/s .
$$
The logarithmic term increases on this range. At each upper endpoint use $\log x\le (x-1/x)/2$ for $x\ge1$, obtained by differentiation. This gives lower bounds $108/845>1/8$ and $10/147>1/16$ respectively. Beyond this use monotonicity of the upper sieve function. The [two slope lemmas](ChenProducts.lean) verify the weaker constants used in the grid directly from the differential expression and the lower bound on the function. They use the tangent inequality for the logarithm.

Round $\sup e/\inf v$ up to a multiple $s$ of $2^{-24}$ and $\inf d/\sup v$ down to a multiple $h$. The decrease in $\mathcal F$ is at least $\int_s^{s+h}g(w)\,dw$. Round that integral down in units of $2^{-60}$. The first part is the difference of two reciprocals times 2 and the constant parts are binary fractions. Multiply by the lower factor
$$
\frac{Q}{(i+1)(j+1)(k+1)^2}
$$
from the cube volume and the largest denominator, then round down again. The loops skip the part with $s\ge7/2$ where this rule gives zero. [ChenGrid.lean](ChenGrid.lean) checks the integer totals in the kernel. [chen_grid.cpp](chen_grid.cpp) uses separate loops with signed intermediate arithmetic and reproduces them.

| Correction | Positive cells | Numerator over $2^{60}$ |
|---|---:|---:|
| Initial | 31,306 | 29,046,954,338,414,832 |
| Quotient | 81,963 | 66,944,313,157,426,310 |
| Combined | 113,269 | 95,991,267,495,841,142 |

**Checked integral bound.** [Mesh.legal and Mesh.exact_lower](ChenIntegral.lean) refer to the actual patches selected by the two loops. Given a continuous extension of $\mathcal F$ satisfying the [sieve equations and monotonicity](ChenDecay.lean), Lean proves the integral over these patches is at least the combined numerator divided by $2^{60}$. The proof includes the [branch conditions](ChenChambers.lean), the [pointwise minorant](ChenCell.lean) and the [identity with the loop sums](ChenSum.lean). The extension below 1 does not affect the integrals, since $e/v>1$ on each open cube.

Using the transfer from the signed prime sums described above yields the proposed survivor coefficient
$$
\frac72\log3-4\log2-2\log(9/7)
 +\frac{95991267495841142}{2^{60}}>0.65318 .
$$
To combine the corrections, fix both finite patches and any tolerance first. Shrink both patches and reserve all power losses within that tolerance. Take the small-prime and box parameters for both signed realizations at once, then let $Y$ increase, and finally let the tolerance decrease to zero. This is the order of limits used in the cited argument.

**Scope.** The external transfer above, including signed coefficient realization, is a proposed mathematical argument. Lean proves the correction integral bound, the arithmetic, a finite sieve comparison and the consequences of the analytic estimates. It has no axiom for a distribution theorem. The code does not prove that the required weights with their limiting errors exist. None of these calculations bounds the fraction of far products among the survivors.

## Provenance

The correction integrals and admissible levels are due to [Marshall Ratliff](https://doi.org/10.5281/zenodo.24441524). We used a new uniform grid and a simpler piecewise lower derivative estimate so no original adaptive cell file is needed. The selection of a distinguished prime for triples follows [Kelsey Ibarra](https://doi.org/10.5281/zenodo.24545780). The [calculator](aggregate.md) explains the separate role of Green and Tao's theorem. We make no priority claim for these comparisons.
