# Conditional prices for products with known prime factors

The estimates here concern exactly the switched products in [AUDIT.md, (3)](AUDIT.md). They improve the price in units of \(H(x)\) per unit of unsieved mass \(x/\log x\), using information on the exponents of the product's prime factors. They are refinements of the research argument [in the previous note](../README.md), not separately published theorems. The main external input is [Pascadi, Proposition 4.4](https://arxiv.org/pdf/2505.00653v2). The placement after an extra least prime comes from [Ibarra, §7.4](https://doi.org/10.5281/zenodo.24545780).

## Prices and how to combine them

Fix a box of at least three prime factors with total product \(m\asymp X\) and individual exponents bounded away from zero. The target is to sift \(m-2\) and bound the contribution where it is prime. The first stage sifts to \(X^{.2}\). Every bound specifically for this sifted count will be denoted \(K_{.2}\). At the second stage one can subtract a bonus for the range of least prime factors just above \(X^{.2}\). All decisions can be made on sufficiently narrow fixed boxes with small power margins and then passed to the limit. A uniform bound on a larger box follows by subdividing and adding the bounds with the unsieved densities as weights.

A proper nonempty subproduct of the known primes may serve as the first convolution variable, with exponent \(n\). Single primes are allowed. Set
\[
 d(n)=\min(1-n,(2+3n)/5),\qquad
 \widehat d(n)=\min(1-n-5/24,(2+3(n+1/5))/5).
\]
Let \(d_*\) be the largest available \(d(n)\), and \(d_B\) the largest of \(d_*\) and the available \(\widehat d(n)\). Either maximum can be taken over a subset of the choices. Conservative lower bounds suffice. For \(D>.6\) put
\[
 B(D)=\frac2D\int_0^{5D-3}\frac{\log(1+b)}{2+b}\,db.
 \tag{6}
\]
Set \(B(D)=0\) below or at .6. The original integral before substitution, as in Ibarra, shows that \(B(D)\) is increasing. Lower bounds can be taken from Ibarra (7.4) or from the 12-by-12 positive sum in hybrid.py, function extra. With \(z=(5D-3)/(5D-1)\) the latter is \((2/D)\sum_{0\le i,j<12}2z^{2i+j+2}/((2i+1)(2i+j+2))\). This is (14) in [NUMERICS.md](../NUMERICS.md).

The following rules are safe on each box.

1. Start with \(K_{.2}=3.246034\).
2. In [hybrid.csv](hybrid.csv) use the smallest K200_up with row \(d\le d_*\). This improves the first-stage estimate by giving every eligible prefix a common fallback exponent.
3. In the output of [slots.py](slots.py), use any row holding \(1000n\) between columns 1 and 2. Subtract column 6 from **3.246034** to get an alternative upper bound for \(K_{.2}\). The three preceding columns decompose that saving. The tighter [slots5.csv](slots5.csv) gives the corresponding first-stage bound directly in column K200. Take the smallest first-stage bound over those choices and steps 1–2. Do not add gains from two different rows or deduct a gain computed from the original baseline from a price already lowered in step 2.
4. The prime cost is at most this smallest \(K_{.2}\) minus \(B(d_B)\). The choice of \(n\) used for the bonus may differ from the choice for the first stage.
5. Independently, when \(.6\le d_*\le .625\), take the minimum with \(2/d_* - g(d_1)\), where \(d_1\) is the first row in hybrid.csv with \(d_1\ge d_*\) and \(g\) is direct_gain_low. This is the optional improvement of the direct \(2/d_*\) cost. No bonus should be deducted from this latter bound.

To regenerate and check the calculations use the following commands in this directory. The commands use the standard Python library. Run the earlier verify.py once as described in AUDIT.md.

~~~sh
python3 -B -c 'import hybrid as h, check_table as c; c.check(h.third(), h.fourth())'
python3 -B slots.py
python3 -B extended.py
~~~

## Why the product distribution estimates apply

For a subproduct of known primes, the coefficient of the first variable in Pascadi Proposition 4.4 is a convolution of a bounded number of prime indicators on independent short intervals. It is bounded by a constant depending only on their number, by unique factorization. All prime factors are at least a fixed power of the height, so roughness is automatic. For the Siegel–Walfisz condition, at moduli up to a high fixed log power, fix all but one prime of the subproduct. If their product shares a factor with the modulus the two relevant terms both vanish. Otherwise use Siegel–Walfisz on the remaining prime, restricting to the corresponding subinterval after the dyadic product cut and absorbing restrictions by an auxiliary integer as in AUDIT.md. Summing over the other primes costs at most a power of the logarithm times the natural length ratio, by harmonic sums. For larger moduli use the bounded coefficient and integer counting. The second subproduct has bounded coefficients too. Constants can be absorbed by rescaling.

For a fixed first length \(N=X^{n+o(1)}\), the available modulus capacities in exponent form are
\[
 q_1\le n,\qquad 2n+q_2+2q_3\le1,\qquad 2n+5q_2+2q_3\le2 .
 \tag{7}
\]
These are the limiting conditions of Pascadi (4.15). The entries \(q_i\) here denote **exponents**. Use strict margins for the actual estimates. The splitting and separation of signed sieve coefficients, coprimality replacement, and reduction to unsieved mass are those proved in AUDIT.md and [DISTRIBUTION.md](../DISTRIBUTION.md). One can use a different \(N\) for different terms in an estimate. All choices are made on the prescribed boxes before estimating the signed remainders. In particular a nonempty prescribed subset uses fixed individual prime coordinates in the modulus factorization.

For any \(D\le d(n)\) near the interesting range \([.585,.625]\), take capacities \((n,D-n,0)\). The last two conditions are \(D+n\le1,\ 5D-3n\le2\). In this range \(D>n\) whenever the proposed \(D\) is available. Every full square-prefix modulus at level \(D\) splits by the two-factor greedy argument of Pascadi Lemma 5.6. This proves the common fallback. For \(D\ge.6\) all needed upper and lower prefixes through cutoff .2 meet the squares at \(D\) whenever the lower main term is positive. For \(D<.6\) only use this fallback where it raises the previous level and the square tests already hold.

For the terminal bonus, Buchstab's identity subtracts from the sifted count the lower bounds for the terms with prescribed least prime factor \(X^y\) for \(.2<y<d_B/3\). For \(D=d(n)\) the same full-square test applies. For \(D=\widehat d(n)>.6\) take capacities \((n,D-n-y,y)\), placing that prime alone in the third factor. The two tests in (7) become \(D+n+y\le1,\ 5D-3(n+y)\le2\), valid for \(.2\le y\le5/24\). This is exactly Ibarra's second placement, with the residual lower weight split between the two other factors. The resulting saving is (6) by the substitution \(b=D/y-3\). It applies to every upper estimate for the .2-sifted count, since those upper estimates may be combined with a lower estimate on a separate term of the identity.


## Common fallback and interpolation

Write \(D_0=5/8,\ e=.002,\ c_0=.2\), and let \(A(t,u,v)\), \(B(t,u,v,w)\), \(h=t+u+v\) be as in [the previous calculation](../README.md). In the three-prefix loss (15) of [NUMERICS.md](../NUMERICS.md) the integrated level is \(\ell=h+r\). Denote the restriction of that loss to \(\ell>d\) by \(L_3(d)\). In the fourth-prefix saving (6) of the previous note the integrated level is \(\ell=h+w+r\). Denote the restriction of that saving to \(\ell>d\) by \(S_4(d)\). The original saving uses \(A>h+2v\), \(A<\ell\le B\) and \(1\le r/w\le5\), all of which remain in force.

For every available \(d\le d_*\), a valid upper price for sifting to exponent .2 is
\[
 \frac{F(D_0/c_0)}{c_0 e^\gamma}
      + L_3(d)-S_4(d)+2\cdot10^{-12}.
 \tag{8}
\]
Indeed use \(\max(A,d)\) on the triples. Whenever this raises a nonzero lower estimate the full square tests hold. In particular \(2t\le t+2u\) is not needed, since \(2t<.4<d\) independently, and for \(d>A\) one has \(t+2u\le3t\le(1+t)/2\le A\) on \(t\le .2\). For the active fourth expansion use \(\max(B,d)\), retaining only the original active triples \(A>h+2v\). Its improvement over the new reference begins at \(\max(A,d)\), exactly the restriction \(\ell>d\). Extra triples made active by \(d\) can keep their direct lower estimates. The three initial terms at the auxiliary cutoff are unchanged. The spare \(2\cdot10^{-12}\) covers the negligible changes of level there, by the Dickman bound of the earlier calculation.

The computation in hybrid.py cuts the original rational polytopes into strips by the successive \(d\)'s before integrating as in [NUMERICS.md](../NUMERICS.md). A whole strip contributes to the cumulative sum at its lower endpoint and all smaller ones. For \(L_3\) the chords in \(r/v\) have width \(1/16\), ending at 10. Beyond 10 use \(r>.5-t/2-u-v\ge.2-v,\ r\ge10v\), so \(r\ge .2\cdot10/11\). The weighted integral of \(1/(tuv)\) is \(\log^3(100)/6\). Thus the tail is bounded by \(2\mathcal U(10)(11/2)\log^3(100)/6\), where \(\mathcal U(s)=s^2 f'(s)/(2e^\gamma)\). It is added once to each cumulative total except \(d=D_0\), where the loss is zero. For \(S_4\) the original \(1/8\) tangent spacing on \(3\le r/w\le5\) is retained, with two edge bisections on \(1\le r/w\le3\). The resulting numbers of nondegenerate simplices are 92904 and 242367. The first-stage price in hybrid.csv is the smaller of 3.246034 and (8) with the indicated outward rounding.

To obtain the interpolation in step 5, take \(d\ge.6\). At constant level \(d\) the collapsed cost of the .2-sieve is
\[
 F(d/c_0)/(c_0e^\gamma)=2/d+B(d)
\]
by the delay equations. The difference of this expression and \(F(D_0/c_0)/(c_0e^\gamma)\) is, up to \(2\cdot10^{-12}\), the **whole** triple integral of the positive derivative \(2\mathcal U(r/v)/(tuvr^2)\) on \(d<\ell\le D_0,\ r\ge2v\), before imposing \(A<\ell\). This follows by the same three integrations of the delay equations as in (3) of the previous note, changing only the three terms at the tiny cutoff. At \(d=.6\) take \(c_0\) from below before passing to the limit. Consequently the improvement in (8) over \(2/d+B(d)\) is at least the sum of two nonnegative integrals, less at most \(4\cdot10^{-12}\).

* The whole triple integral with \(d<\ell\le A\).
* The fourth integral \(S_4(d)\).

Both are decreasing in \(d\). For \(d\le d_1\) their sum is at least the sum at the next tabulated \(d_1\). That sum is at least \(2/d_1+B(d_1)-K_{.2}(d_1)\) up to the displayed cutoff errors, since the table uses the upper bound (8) for every \(d_1\ge .6\). Thus direct_gain_low is rounded down from \(2/d_1+B_{\rm low}(d_1)-K_{.2}(d_1)-5\cdot10^{-12}\), clipped at zero. The code checks that inequality in every row. Finally subtract \(B(d)\) from the first-stage expression. This proves the bound \(2/d-g(d_1)\) in step 5. If a guaranteed lower bound \(d\) is used instead of the exact \(d_*\), one may realize that fixed level with the same prime producing \(d_*\), so the proof still applies.


## Using a known factor to raise the fourth level

Here we return to the original .2-sieve price 3.246034. Its proof first bounds the .2-sifted term, since that term is at most the count sifted to any fixed smaller power before taking limits. On the original active triples, a further increase in the fourth-prefix level from \(B\) to \(B'\) saves the integral from (6) of [the previous calculation](../README.md) with \(B<\ell\le B'\). This interval is disjoint from the original fourth saving. In detail, the new integral is over
\[
 e\le w\le v\le u\le t\le .2,\quad
 h+2v<A,\quad B<\ell=h+w+r\le D_0,\quad 1\le r/w\le5,
 \tag{9}
\]
subject to the additional acceptance tests below. Its integrand is
\[
 \frac{2\mathcal J(r/w)}{tuvwr^2},
 \qquad\mathcal J(s)=-s^2F'(s)/(2e^\gamma).
\]
The procedure starts from (9) and removes the old \(A\) and all old \(B\) candidates using exactly the same comparisons as before. The routine uncovered builds these regions. No new negative triples are required. For fixed prime exponents the largest admissible level is used. Each accepted value of \(\ell\) is below such a level. Thus it is enough to cover subsets of the level integral. There is no need for the factorization to hold at lower integration levels.

Suppose \(n\in[l,h_1]\) is the exponent of an available subproduct. The script uses \(1000l,1000h_1\) as integers. Take a nonempty subset of the **four prescribed sieve factors**, of exponent sum \(S\). In each construction all these factors are assigned to one modulus factor, and the residual sieve factors will occupy the other two. Once those other two factors can hold the remaining prescribed primes, their leftover exponents sum to at least the residual sieve level. The residual square-prefix test gives a greedy splitting, by placing each new prime in a bin whose remaining capacity exceeds it. As usual all comparisons can be made with strict slack on compact interior cells, letting the margins tend to zero.

### Fixed third modulus factor

Set \(q_3=S,\ q_1=n,\ q_2=D-n-S\). In (7) the limiting level is \(D=d(n+S)\). To ensure \(D\ge\ell\) it suffices to have
\[
 2+3(l+S)\ge5\ell,\qquad 1-h_1-S\ge\ell.
\]
Split the remaining prescribed exponents into groups of sums \(\alpha,\beta\) for the first and second capacities. A sufficient condition is
\[
 \alpha\le l,\qquad 2\ge 2(h_1+S)+5\beta,\qquad 1\ge2(h_1+S)+\beta .
\]
Indeed the last two inequalities give \(d(n+S)\ge n+S+\beta\). This condition is tested for every assignment by assign. Alternatively, writing \(p_j\) for the remaining exponents in decreasing order, apply the two tests for \(\ell\) also to each \(S+\sum_{i<j}p_i+2p_j\). Then the remaining prescribed factors can themselves be placed greedily. This is the test gates. The actual assignment may vary with the first length, which is permissible.

### Fixed middle modulus factor

Set \(q_2=S,\ q_1=n,\ q_3=D-n-S\). Then \(D=\min((1+S)/2,1-3S/2)\) is the limiting level. Check it is at least \(\ell\) and split the remaining exponents into sums \(\alpha,\beta\) for the first and third capacities. It suffices that
\[
 \alpha\le l,\qquad 1\ge2h_1+S+2\beta,\qquad
 2\ge2h_1+5S+2\beta .
\]
This is center. The script takes the masks with binary values \(5,6,9,10,11,12,13,14\), using bit positions \(0,1,2,3\) for \(t,u,v,w\). The method only needs a sufficient collection.

### Fixed first modulus factor

Set \(q_1=S\le l\) and \(q_2+q_3=D-S\). Assign the remaining prescribed factors into sums \(\beta,\chi\) for the second and third capacities. The feasible interval for \(q_2\) is
\[
 \max\{\beta,2n+2(D-S)-1\}
 \ \le q_2\le\
 \min\{D-S-\chi,(2-2n-2(D-S))/3\}.
\]
At \(D=\ell\) the comparison \(\beta+\chi\le\ell-S\) holds with positive slack since \(r>0\). The other three tests hold if
\[
 8(h_1+\ell-S)\le5,\quad 2h_1+2(\ell-S)+3\beta\le2,\quad
 2h_1+\ell-S+\chi\le1.
\]
All three give upper bounds on \(D\), so the maximum feasible level is at least each accepted \(\ell\). This is first.

The three placements are applied in the order shown. After a subset is accepted by a placement, that portion is removed from the search for the other placements. For each prescribed subset the accepted region is the union over the possible assignments. It is partitioned by the first assignment for which the tests hold. There is no overlap in the integrated density except on null boundaries. In particular the price attached to a known \(n\) is independent of which placement is used at another choice of the four sieve primes.

## Exact integration for the known-factor prices

On \(1\le r/w\le3\) one has \(\mathcal J=1\). Consider a simplex with homogeneous vertex rows \(p_i\), \(1\le i\le6\), in the coordinates \(t,u,v,w,r,1\), and determinant magnitude \(\Delta\). Rescale each row by an arbitrary positive integer \(\lambda_i\). Map barycentric coordinates \(\beta_i\) to the affine point obtained by normalizing \(\sum_i\lambda_i p_i\beta_i\) by its last coordinate. The Jacobian has numerator \(\Delta\prod_i\lambda_i\) and denominator that last coordinate to the sixth power. This follows by differentiating the fractional linear map in five independent barycentric coordinates, or by taking its six-dimensional homogeneous determinant before dividing. The integrand \(2/(tuvwr^2)\) has homogeneity minus six, so the denominator cancels exactly. The reciprocal monomial is convex on the positive orthant, since its logarithm is convex. Jensen's inequality at the barycenter now gives a lower bound
\[
 \frac{2\cdot6^6\Delta\prod_i\lambda_i}
 {120 s_t s_u s_v s_w s_r^2},\qquad s_j=\sum_i\lambda_i p_{ij}.
\]
The routine Jensen in slots.py chooses the positive integers using two balancing iterations on the column sums. No efficiency or optimality of the balancing is assumed in proving the bound. It rounds the contribution down at scale \(10^{20}\).

For \(3<r/w\le4\) and \(4<r/w\le5\), extended.py uses the midpoint tangents of \(\mathcal J\) and the affine-weighted Jensen inequality already proved in [NUMERICS.md](../NUMERICS.md). Nonnegativity at both ends of each interval is checked by the tangent routine. These contributions are separately rounded down. The three amounts are added before subtraction from 3.246034. For the coarser slots.out only \(1\le r/w\le3\) is counted.


## Full table for known exponents .08 to .50

[prices1.csv](prices1.csv) has 420 intervals with endpoints given in thousandths. [prices5.csv](prices5.csv) has 84 coarser intervals. Kprime in either file is an upper bound for the **prime** price throughout the row, and K200 is the corresponding first-stage bound. slot_cap and hybrid_cap are the alternative first-stage bounds, bonus is a single lower bound on the saving after the first stage, and direct_cap is the optional independent estimate from step 5 above. If several prime or subproduct exponents are available, one may choose the smallest applicable Kprime on that box. In particular do not subtract another least-prime bonus from Kprime. For a known exponent interval meeting several rows use the largest of the relevant bounds for that coordinate. An interval lying outside the table can still use the baseline 3.246034.

The first 54 rows of width .005 are computed by extended.py. Twelve more rows in [slots_extra.csv](slots_extra.csv) extend the known-factor calculation from .350 to .410. Beyond .410 use the original first-stage estimate. To generate the tables from scratch after the earlier hybrid check, run from this directory.

~~~sh
python3 -B extended.py > slots5.csv
python3 -B - <<'PY' > slots_extra.csv
from extended import setup, row
parts = setup()
for n in range(350, 410, 5):
    print(*row(n, n+5, parts), sep=',')
PY
python3 -B prices.py
~~~

The program prices.py also uses a sharper version of the terminal bonus, as follows. Split \(1/5\le y\le 5/24\) into 256 equal intervals \([p,q]\). Let \(n\in[l,h_1]\). The first two placements of the terminal prime permit \(D=d(n)\) and \(D=d(n+y)\) respectively when these give \(D>3y\), by exactly the preceding argument. For the latter, the prime occupies the third factor, leaving capacities \(n,D-n-y\) for the residual weight. The condition \(d(n+y)>3y\ge.6\) gives \(1/3<n+y<.4\) and thus \(D-n-y>0\).

A third placement is useful when \(y<n\). Put the terminal prime alone in the first factor. Choose
\[
 q_1=y,\qquad q_2=1/4,\qquad q_3=3/8-n,\qquad D=y+5/8-n .
\]
The last two inequalities in (7) are equalities, and the residual lower weight splits greedily between the other two factors. As usual one uses a small loss to get strict inequalities. The condition \(D>3y\) implies \(n<.225\), so both residual capacities are positive. This placement improves the terminal bonus when \(n\) is slightly above .2. It may be used even if a different prime or subproduct was chosen for the first stage.

For the numerical test take the maximum of the following guaranteed levels on the rectangle:
\[
 \min(d(l),d(h_1)),\quad
 \min(d(l+p),d(h_1+q)),\quad
 p+5/8-h_1\quad\text{if }q\le l.
\]
The first two are valid since \(d\) is concave. The worst-case level from Ibarra's \(\widehat d\) may also be retained. Call the largest one \(D\). Ignore the interval if \(D\le3q\). Otherwise the pointwise saving per \(dy\) in units of \(H(x)\) is at least
\[
 \frac{2\log(D/q-2)}{q(D-p)}.
\]
Indeed the exact density at level \(D\) is \(2\log(D/y-2)/(y(D-y))\), by the lower sieve at argument \((D-y)/y\in[2,17/8]\). Bounding the numerator and both factors of the denominator separately proves the claim. A weak guaranteed level is permitted because the residual lower weights fit whenever the larger capacities have room. At endpoints take margins as in the other estimates. The script takes the larger of this panel sum and the lower series bound from (6) for the available constant level. For \(l\ge .225\) it just uses the latter. The displayed price is rounded upwards at scale \(10^{12}\).
