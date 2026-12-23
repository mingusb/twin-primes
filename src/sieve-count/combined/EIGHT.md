# Independent upper certificate for the eight signed integrals

This note verifies the first numerical input of [AUDIT.md](AUDIT.md). The equations come from [Lichtman, §7.1](https://arxiv.org/pdf/2309.08522v1), with levels (5.7)–(5.8) of [Pascadi](https://arxiv.org/pdf/2505.00653v2) and the correction to the order of the second \(w\) in his proof of Corollary 1.4. Our bound is for the sum of the eight **formal** integrals. The exceptional range of \(G_5\) still requires the separate charge \(E\) in the actual count, as in [Ibarra, §9.2](https://doi.org/10.5281/zenodo.24545780). No printed numerical values of the eight integrals are assumed.

Run from the present directory.

~~~sh
python3 -B eight.py
~~~

The script imports anchor.py and certify.py in this directory and the polynomial and polytope routines in ../baseline.py and ../poly.py. Only Python 3.10+ and its standard library are needed. It checks
\[
 G/e^\gamma<15.430529,\qquad G<27.482889 .
\]
Here \(G=\sum_{i=1}^8G_i\). The decision to work in units \(G/e^\gamma\) also gives a direct replacement for that term in the final ledger.

## Reduction

Use \(a=.12313,\ b=.163,\ \mu=.210,\ c=.211,\ T_0=.24589,\ d=.275\) and \(e=.002\). Let \(L=5/8\), \(D(t)=\min((1+t)/2,1-3t/2)\), \(R_t=D(t)-t\). Write \(P(t,u,v)\) for the limiting level of Pascadi (5.8) with ordered inputs \(e\le v\le u\le t\le\mu\). This is the function called \(A\) in [the original three-prefix calculation](../README.md). The reduction to the six level tests q3 in ../poly.py is still valid for \(t\le.210\), as only \(t\le1/4\) and \(v\le u\le t\) are used. Indeed \(D(t)\ge D(u)\), and the second \(w\)-candidate has no larger minimum than the first. Whenever the first misses its threshold it is dominated by \(D(t)\).

Replace every level at the auxiliary cutoff \(x^e\) by \(L\). The only other occurrences of \(e\) are integration endpoints, which are kept. All old and new auxiliary arguments exceed 39, since the level is at least \(1/2\) and the sum of the at most two prescribed exponents is at most \(2\mu\). The Dickman estimate in Ibarra's proof of Theorem C or [the earlier note](../README.md) bounds either change to \(F/e^\gamma,f/e^\gamma\) by \(2/(39\cdot38!)\). Less than 50 copies, prime harmonic integral less than \(10^2\), and the factor \(1/e=500\) give total error below \(10^{-10}\).

In the triple terms first take level \(L\) everywhere, then add back the correction for replacing \(P\) by \(L\). For fixed \(\lambda\) use
\[
 U(\lambda,z)=\frac{F(\lambda/z)}{2e^\gamma z},
 \qquad V(\lambda,z)=\frac{f(\lambda/z)}{2e^\gamma z}.
\]
The delay equations give \(\partial_z U(\lambda,z)=-V(\lambda-z,z)/z\) for \(\lambda/z>1\) and \(\partial_z V(\lambda,z)=-U(\lambda-z,z)/z\) for \(\lambda/z>2\). Successive integration at common levels collapses the triples as follows. At this stage the units are \(G/(2e^\gamma)\).

* \(G_1\) gives \(4U(L,a)+U(L,b)\).
* For each \(G_2,G_3,G_4\), the shared \(G_0\) gives \(-\int_a^\mu V(L-t,a)\,dt/t\). Their other terms give \(-\int_\mu^s V(R_t,a)\,dt/t\), with \(s=d,c,T_0\) respectively.
* \(G_5\) gives the pair integral on \(a\le u\le t\le c\), with integrand \(U(r_t-u,a)\), where \(r_t=L-t\) for \(t<\mu\) and \(r_t=R_t\) for \(t>\mu\).
* \(G_6\) gives \(c\le t\le T_0,\ a\le u\le b\), integrand \(U(R_t-u,a)\).
* \(G_7,G_8\) together give \(a\le t\le c,\ a\le u\le\min(t,b)\), integrand \(U(r_t-u,u)\).

The pair measure is \(dt\,du/(tu)\). All collapsed upper arguments exceed 1 and lower arguments exceed 2. These statements concern the formal functions, including the \(G_5\) range excluded from direct use of the distribution theorem.

For the negative terms use \(V(r_t,a)\ge\log((r_t-a)/a)/r_t\). Equality holds through \(r_t/a=4\), and above 4 the inequality follows by \(sF(s)/(2e^\gamma)\ge1\). For the positive pairs use \(U(r_t-u,z)=1/(r_t-u)\) through \((r_t-u)/z=3\), allowing a small extra term above 3 below. Integrating over \(u\) gives the one-dimensional part of the anchor in units \(G/e^\gamma\):
\[
 2\int_a^d\frac{\log q(t)}{t r_t}\,dt,\qquad
 q(t)=\frac{a}{r_t-a}
 \left(\frac{p}{r_t-p}\right)^{\mathbf1_{t<T_0}}
 \left(\frac{t}{r_t-t}\right)^{\mathbf1_{t<c}},\qquad p=\min(t,b).
 \tag{1}
\]
For instance on \([a,c]\) the two pair integrals each supply one copy of \(\log((r_t-a)/a)\), cancelling two of the three negative singletons. This leaves exactly the first factor of \(q\).

## Small corrections and scalar integration

Write \(J(z)=zF(z)/(2e^\gamma)\). For \(3\le z\le5\),
\[
 J(z)=1+I(z),\qquad I(z)=\int_2^{z-1}\frac{\log(w-1)}w\,dw.
\]
In particular \(I(3+h)\le h^2/4\) for \(0\le h\le2\) since \(\log(1+s)/(2+s)\le s/2\). For \(5\le z\le6\) there is the additional term
\[
 \int_4^{z-1}\frac{dw}{w}\int_4^w\frac{I(v-1)}{v-1}\,dv\le (z-5)^4/576 .
\]
The series at (14) of [NUMERICS.md](../NUMERICS.md) with 48 terms per index and its geometric tail bound evaluates \(I(z)\). Include the additional bound above when computing \(4J(L/a)+J(L/b)\).

The only pair arguments above 3 occur for \(t,u\) near \(a\) where \(r_t=L-t\). Put \(\xi=L-5a=.00935,\ x=t-a,\ y=u-a\). The excess is bounded by \((\xi-x-\alpha y)_+^2/(4a^2(L-t-u))\), where \(\alpha=1\) for \(z=a\) and \(\alpha=4\) for \(z=u\). On its support \(tu\ge a^2,\ L-t-u\ge3a\). Enlarge to \(x,y\ge0\). The integral of \((\xi-x-\alpha y)_+^2\) is \(\xi^4/(12\alpha)\), giving a total excess bounded by \(\xi^4(1+1/4)/(144a^5)\). Including \(G_1\) and converting to units \(G/e^\gamma\) gives
\[
 2\left(\frac{4J(L/a)+J(L/b)}{L}+\frac{5\xi^4}{576a^5}\right)
 \le21.818388045978 .
\]

Split (1) at \(a,b,\mu,c,T_0,1/4,d\). On each interval \(f=\log q\) is a signed sum of at most six logarithms of affine functions with values in \([.12,1]\) and slopes of magnitude at most 3.5 whenever that factor is present. Thus \(|f|\le18,\ |f'|\le180,\ |f''|\le5400\). For \(g=1/(tr_t)\), \(t\ge .123,\ r_t\ge .3125,\ |r_t'|\le2.5\) yield \(g\le27,\ |g'|\le450,\ |g''|\le12000\). For the last inequality use \(g''=2g(t^{-2}+r_t'/(tr_t)+(r_t'/r_t)^2)\). Consequently \(|(fg)''|\le600000\). Use 4096 composite midpoint panels per interval, adding \(2\cdot600000(h-l)^3/(24\cdot4096^2)\) on each \([l,h]\). The outward-rounded logarithms are those of [AUDIT.md](AUDIT.md), with factors of 4 split off as needed. The entire anchor, including (1), is at most \(15.243303651880\).


## The triple correction

Let \(h=t+u+v\) and \(\mathcal U(s)=s^2 f'(s)/(2e^\gamma)\) for \(s>2\). For each occurrence of a negative triple, differentiating \(f\) in the integrated level \(\ell=h+r\) shows that the cost of using \(P\) in place of \(L\), in units \(G/e^\gamma\), is
\[
 \int_{r\ge2v,\ P(t,u,v)<h+r\le L}
       \frac{2\mathcal U(r/v)}{tuvr^2}\,dt\,du\,dv\,dr .
 \tag{2}
\]
The original domain has \(e\le v\le u\le t\le\mu\), with multiplicity given below. The rows follow by adding the six ranges of Ibarra §9.3, p. 21, before the extra conditions on \(T-P\) and \(G_5\) used for his separate improvements. Equivalently they follow directly from the triple terms in Lichtman §7.1.

| \(t\) | \(u\) | \(v\) | multiplicity |
|---|---|---|---:|
| \(t<a\) | all | all | 5 |
| \(a<t<b\) | \(u<a\) | all | 4 |
| \(a<t<b\) | \(u>a\) | \(v<a\) | 3 |
| \(a<t<b\) | \(u>a\) | \(v>a\) | 2 |
| \(b<t<\mu\) | \(u<a\) | all | 3 |
| \(b<t<\mu\) | \(a<u<b\) | \(v<a\) | 2 |
| \(b<t<\mu\) | \(a<u<b\) | \(v>a\) | 1 |
| \(b<t<\mu\) | \(u>b\) | \(v<a\) | 1 |

The missing region has zero weight. All comparisons at endpoints are up to null sets.

Apply the algorithm for (15) of [NUMERICS.md](../NUMERICS.md), with the following changes.

1. Replace the upper limit .2 by \(\mu\) and cut the resulting polytopes into the eight regions above, with their multiplicities. This gives 39 convex polytopes before slicing in \(r/v\).
2. Above \(r/v=11\), use \(r>P-h\ge.5-t/2-u-v\ge.185-v\), hence \(r\ge .185\cdot11/12\). Since \(\mathcal U\) decreases, the weighted tail is at most \(5\cdot 2\mathcal U(11)(12/(.185\cdot11))\log^3(105)/6\). The script uses \(\log(105)<4.8\) and \(\mathcal U(11)\le 2624493915/10^{18}\) from the delay equation enclosures. This gives \(<.000002852561\).
3. Use chords on intervals of length \(1/64\) for \(2\le r/v\le11\). The \(\mathcal U\) recurrence is unchanged with mesh \(2^{-15}\). The polynomial majorants for reciprocal products are as in the earlier note, with Chebyshev degrees 8, 11, 13, 15, 16, 17, 18 for range ratios 2–8, and 20 for larger ratios. The choice of degree affects only the tightness.

The calculation uses 152126 nondegenerate simplices. It gives a total correction at most .187224708353. Including the anchor and auxiliary-level error above gives \(G/e^\gamma\le15.430528360332\).

Finally \(e^\gamma<1.7810724181\). Indeed with \(n=2^{17}\), \(H_n-\log n-\gamma=\sum_{j\ge n}\int_j^{j+1}(1/t-1/(j+1))\,dt\ge\frac12\sum_{j\ge n}(j+1)^{-2}>1/(2(n+1))\). The script rounds each harmonic summand upward, rounds \(\log2\) down and uses an exponential series with 20 terms and tail at most twice the next term. This gives \(G\le27.482888459297\).
