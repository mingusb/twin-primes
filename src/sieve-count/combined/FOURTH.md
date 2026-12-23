# Independent improvements for negative triples

## Definition of the correction

The direct counting terms are normalized by \(2H(x)\) throughout this file, as in Ibarra's (9.7). Use the triple domain and multiplicities of [EIGHT.md](EIGHT.md) with the additional exclusion \(t+2u\ge D(t)\), where \(D(t)=(1+t)/2\) for \(t\le .210\). Thus we keep \(1-t-4u>0\). Only the \(G_5\) domain can meet the excluded part. The signs, the full support tests and the level choices are proved in [ANALYTIC.md](ANALYTIC.md). We will not use any numerical value from Ibarra's (9.8).

Put \(h=t+u+v,\ e=.002,\ L=.625\). Denote the available triple level by \(A=A(t,u,v)\). Keep triples with \(A>h+2v\). On each, expand the negative triple once more:
\[
 -S_{t,u,v}(v)=-S_{t,u,v}(e)+
       \sum_{e\le w<v} S_{t,u,v,w}(w) .
\]
Here \(w\) runs through prime exponents. The direct cutoff \(e\) for the first term retains total level \(A\). The delay equation for the lower sieve shows that if every fourth term also had that level, the combined classical main term would equal the former one. This step is exact in the limiting integrals. Define \(p=h+w\) and let \(B\) be the largest of \(A\) and the five accepted fourth candidates in [ANALYTIC.md](ANALYTIC.md). This definition is used for both savings below. At level \(B\), the upper argument \((B-p)/w\) is greater than 1 since \(B\ge A>h+2v\). We first lower the cost by raising the level from \(A\) to \(B\), and then lower the cost at level \(B\) by the twofold argument. The two savings occur in sequence on the same prefix.

## First contribution

Let \(\mathcal J(s)=-s^2F'(s)/(2e^\gamma)\). Differentiating the normalized upper cost \(\mathcal F((\ell-p)/w)/w\) in total level \(\ell\) gives \(-\mathcal J((\ell-p)/w)/(\ell-p)^2\). Drop the portion with \((\ell-p)/w>7\) to obtain a lower bound on the saving
\[
 Q_4=\int_{\substack{e\le w\le v\le u\le t\le .210,\quad 1-t-4u>0\\
        h+2v<A<p+r\le B,\quad w\le r\le7w}}
 \frac{m(t,u,v)\mathcal J(r/w)}{tuvwr^2}\,dt\,du\,dv\,dw\,dr ,
 \tag{11}
\]
where \(m\) is the multiplicity table in EIGHT.md. We use strict inequalities only up to sets of measure zero. At \(B=A\) the interval is empty. The factor in front of \(\mathcal J\) is 1, since the previous rectangular sieve used units \(H(x)\) and here the units are \(2H(x)\). The code divides its rectangular-sieve expression by 2.

The script fine_four.py constructs (11) by the same half-space tests and exact pulling triangulation as [NUMERICS.md](../NUMERICS.md). With the ordered coordinates fixed, the initial simplex has \(0\le w\le v\le u\le t\le.210,\ w\le r\le7w\). Intersect with \(w\ge e,\ p+r>h+2v,\ 1-t-4u>0\). Take the union of the regions where one of the five candidates is admissible and at least \(p+r\). Remove the union where \(A\ge p+r\), and require \(A\ge h+2v\). This gives the desired support before cutting into the multiplicity pieces. On this support the operation of intersecting with a largest available level never presumes availability of all intermediate levels.

For \(1\le r/w\le3\), \(\mathcal J=1\). Use the rescaled-vertex Jensen formula in [HYBRID.md](HYBRID.md). For \(3\le r/w\le5\), split into strips of width \(1/8\) and use the corresponding affine lower bounds proved in NUMERICS.md. Here and below convexity on \([3,\infty)\) follows from
\[
 \mathcal J'(s)=-\frac{s\,\mathcal U(s-1)}{(s-1)^2},\qquad
 \mathcal U(s)=s^2f'(s)/(2e^\gamma)
\]
and monotonicity of \(\mathcal U\) on \([2,\infty)\).

For \(5\le r/w\le7\) the same width is used with the following rigorous tangent construction. With mesh \(1/m=1/512\), bound \(\mathcal J(j/m)\) below by right rectangles for
\[
 \int_{j/m}^{9}\frac{s\mathcal U(s-1)}{(s-1)^2}\,ds.
\]
The integrand decreases and \(\mathcal J(9)\ge0\). The mesh values of \(\mathcal U\) are bounded by the recurrence of NUMERICS.md at internal spacing \(2^{-15}\). Each rectangle contributes at least \(i\,\mathcal U_{\rm low}((i-m)/m)/(i-m)^2\), rounded down at scale \(10^{18}\). At each strip midpoint \(j/m\) the slope of the tangent is \(-jm\,\mathcal U((j-m)/m)/(j-m)^2\). For an affine lower bound \(a-bs\), round the intercept down with the lower endpoint of \(\mathcal U\), and \(b\) up with its upper endpoint. If the bound is negative at the right endpoint, keep only the lower bound for \(\mathcal J\) at that endpoint as a constant. The script checks nonnegativity on each strip.

For each simplex with homogeneous vertex rows \(p_i\) choose arbitrary positive integer rescalings \(z_i=\lambda_i p_i\), as in HYBRID.md. Define \(m_i=a z_{i,w}-b z_{i,r},\ M=\sum_i m_i\) for the scaled integer tangent parameters. In the new barycentric chart the numerator is the affine function of mean \(M/6\). For its probability normalization, the coordinate barycenter is
\[
 \frac{\sum_i z_i(M+m_i)}{7M}.
\]
This follows by the first and second moments of barycentric coordinates on a 5-simplex. Apply Jensen at this point to \(1/(tuv w^2 r^2)\), a convex reciprocal monomial. The homogeneous degree together with the affine numerator is \(-6\), so the same projective Jacobian cancellation as in HYBRID.md holds. The two balancing steps affect only tightness. All lower contributions are floored at the stated integer scales. The 140095 nondegenerate simplices give
\[
 Q_4\ge .031272407291 .
\]

## Sharper twofold integrals

The pointwise score and the direct terms of the twofold bound are those of [AUDIT.md, (4)](AUDIT.md). To improve its switched term let \(\phi=(1-p)/(B-p)\), and let \(s\in[2.30,2.99]\) be the selected row. The normalized argument \(s_*=(B-p)/w\) satisfies \(s_*\le s\). Since \(p\ge4w\),
\[
 B=p+s_*w\le p(1+s/4),\qquad
 \phi\ge\frac1B+\frac4s(1/B-1)\ge1.6+2.4/s .
 \tag{12}
\]
For the earlier pair corrections use instead \(\phi\ge2+1/s\) from AUDIT.md. Both lower bounds make \(s\phi-3\ge2\).

Use the switched coefficient \(K_*=3.237328\) per unit of mass in units of \(H(x)\). The eligible exponents of an earlier pair include \(t\in[.210,.275]\). For a fourth prefix with \(s_*\le3\), \(p\ge4B/7\ge2/7\). If \(t\ge.14\), use it directly. Otherwise \(t+u\ge p/2\ge1/7>.14\) and \(t+u<.28\), so use that proper subproduct. All of \([.14,.28]\) has price \(\le K_*\) by prices1.csv. These are products with the three additional factors of the twofold switch, so the proper-subproduct condition is automatic. The coefficient \(K\) in Ibarra's convention is \(2K_*\). The switched multiplier in (4) of AUDIT.md is consequently \(K_*/4\).

Write the three added exponents as \((B-p)\alpha,(B-p)\beta,(B-p)\chi\), in increasing order. Then
\[
 q=\frac{\phi-\alpha-\beta-\chi}{\beta}
 \ge(\phi-1/s)/\beta-2 .
\]
Let \(y=1/\beta\), so \(s\le y\le r\). The script buchstab.py starts with \(c_0=.567144\) for \(\omega(q)\) on \(q\ge2\) and improves this to \(c_1=.5644\) on \(q\ge3\), \(c_2=.5616\) on \(q\ge7/2\). The bounds on \([3,5]\) and \([7/2,5]\) follow from the interval recurrence in AUDIT.md with mesh \(2^{-16}\). Since \((q\omega(q))'=\omega(q-1)\), the final bound propagates from \([4,5]\) to all \(q\ge5\).

For a guaranteed lower bound \(\phi_0\) use \(z_j=\max(s,(q_j+2)/(\phi_0-1/s))\) for \(q_1=3,\ q_2=7/2\). Recover from the original switched majorant the additional saving
\[
 \frac{K_*}{4}\sum_{j=1}^2(c_{j-1}-c_j)
 \int_{z_j}^{r}\log(r/y)\log(y/s)\,dy ,
\]
where an empty interval contributes zero. For \(z<r\) this integral is
\[
 (r+z)\log(r/z)-2(r-z)
 +\log(z/s)\big(r-z-z\log(r/z)\big).
\]
The outward rounding of every logarithm is as in AUDIT.md. All lower corrections here are nonnegative. At \(s=2.3\) the pair and fourth lower values are .018600920790 and .018640866662 respectively. The same procedure evaluates the whole 70-row table.


## Second contribution at the actual raised level

The fourth positive term at level \(B\) permits the deduction \(k_j/(B-p)\) per unit of prime harmonic measure whenever \(1<s_*=(B-p)/w\le s_j\), for the row with certified step \(k_j\). This includes the option of lowering the actual cutoff to \((B-p)/s_j\) in exponent units. Introduce thresholds
\[
 z_i=1.05,1.10,\ldots,2.25,\quad 2.30,2.31,\ldots,2.99 .
\]
For \(z_i<2.30\) use the step from the 2.30 row, and otherwise use the step at \(s_j=z_i\). Put \(b_i=k_j/z_i\) and append a zero value after the last entry. The script checks the strict decrease of this sequence. If \(s_*\le z_i\), the gain is at least \(b_i/w\). The telescoping identity
\[
 \sum_i(b_i-b_{i+1})\,\mathbf1_{B\le p+z_i w}
\]
gives exactly the largest such \(b_i\) or zero. For \(z_i<2.30\), use the cutoff belonging to 2.30, not one belonging to \(z_i\). Only the denominator estimate uses the smaller threshold.

Consequently a lower bound on this second contribution is
\[
 Q_{\rm two}=\sum_i(b_i-b_{i+1})
 \int_{\substack{e\le w\le v\le u\le t\le.210,\quad 1-t-4u>0\\
                  h+2v<A,\ B\le p+z_iw}}
 \frac{m(t,u,v)}{tuv w^2}\,dt\,du\,dv\,dw .
 \tag{13}
\]
For each term, actual_q.py begins with the same ordered simplex and the nonexceptional square constraint. It removes the union where \(A\ge p+z_iw\), then the union where any admissible fourth candidate is at least that threshold. Membership in such a candidate includes its complementary square tests at the candidate itself. The code retains \(A\ge h+2v\) and intersects the resulting polytopes with the multiplicity regions. All ambiguous equality sets are finite unions of hyperplanes and have measure zero.

For a 4-simplex with determinant magnitude \(\Delta\), rescaled rows \(\lambda_i p_i\), and coordinate sums \(s_j=\sum_i\lambda_i p_{ij}\), use the projective Jensen lower bound \(5^5\Delta\prod_i\lambda_i/(24s_t s_u s_v s_w^2)\). The proof is the same as in HYBRID.md in dimension four. The 348978 nondegenerate simplices give
\[
 Q_{\rm two}\ge.009975512705.
\]
Together (11) and (13) give \(Q_T\ge.041247919996\). These terms replace Ibarra's \(Q_T\) completely. They include no part of the earlier positive-pair correction \(J\), which applies at \(t\ge\mu\). They also contain no contribution from \(E_c\).

To run these bounds separately use the following commands.

~~~sh
python3 -B fine_four.py
python3 -B buchstab.py
~~~

For an independent weaker check, qfour.py uses a shorter fourth range and a simpler twofold lower estimate obtained at the maximum possible level \(5/8\). The simpler estimate is omitted from the final sum.
