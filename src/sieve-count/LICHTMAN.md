# A separate route using Lichtman's product theorem

This alternative to the fourth Buchstab calculation uses a weaker coefficient and a shorter chain of results. It gives the analogue of [README.md](README.md), (1), with $K=3.40017$. At $a=1.75$ this gives a strict lower bound $0.297732\,H(x)$ eventually, and at $a=1.687121$ it gives $0.000003\,H(x)$ eventually, with [Runbo Li, Theorem 1.3](https://imar.ro/journals/Mathematical_Reports/Pdfs/2026/1_2/3.pdf) as the total-count input. The certificate is `python3 -B lichtman.py`.

## Product boxes and parameters

Use [Jared Duker Lichtman, *Algebra & Number Theory* 19 (2025), 1–38](https://msp.org/ant/2025/19-1/ant-v19-n1-p01-s.pdf), [DOI](https://doi.org/10.2140/ant.2025.19.1), [arXiv version](https://arxiv.org/pdf/2109.02851). The necessary results are Theorem 2.12 (modified upper sieve), Proposition 3.3 (support factorization), equations (4-12)–(4-15) and (5-15), and Proposition 5.5 in §5.2 (products of primes).

Use the rectangles from the main note, but take the original common grid ratio $\Delta_0=1+(\log(2Y))^{-4}$, with $Y=x+2$. Keeping a whole rectangle enlarged by a factor tending to one in its width is harmless. More precisely, for its upper corner $R,Q$ and $X=RQ$, enlarge to
$$
 R/\Delta(X)<r\le R,\qquad Q/\Delta(X)<q\le Q,\qquad
 \Delta(X)=1+(\log X)^{-4}.
$$
The new widths divided by the old are $1+O(\log\log Y/\log Y)$, uniformly, since $Y/(\log Y)^4\le X\le Y\Delta_0^2<2Y$. The original index gap of at least two ensures $R<Q/\Delta(X)$ for large $Y$, so there is no multiplicity in $rq-2$. Sum the new main terms by comparison to the disjoint original rectangle areas, using the PNT in both windows. There are $O((\log Y)^{10})$ rectangles and a saving of any power of the logarithm in the error of Proposition 5.5.

Both exponents $\epsilon_1=\log R/\log X,\epsilon_2=\log Q/\log X$ exceed $1/3$ and sum to 1. Use $k=2$, residue $+2$, $B=4$, $z=X^{1/4}$ and level $D=X^\theta$ with $\theta=7/12+\eta$, $0<\eta<1/204$. The sieve index is $s=4\theta\in(1,3)$. First keep $\eta$ fixed and choose the small parameter $\epsilon$ in the construction sufficiently small relative to its distance from the endpoint. This leaves the strict slack in Proposition 3.3 and gives $D\le X^{3/5-\epsilon}$. Both primes exceed $z$. Therefore the coprime main term in Proposition 5.5, on the sieve moduli, is exactly the number of elements of the rectangle divided by $\varphi(d)$.

Restrict to odd $z$-smooth integers by a completely multiplicative indicator, which preserves every programmed factorization by application to each factor. The sieve sums are over squarefree integers. In (5-15) the small-prime part is already squarefree. If a convolution counts a repeated larger prime $p\ge D^{\epsilon^2}$, its absolute remainder costs only $O(X^{1-c_\epsilon})$ in aggregate. Indeed the coefficients are divisor bounded and the trivial estimate on the rectangle is $O(X/d+1)$ for the congruence count by injectivity. Use $1/\varphi(d)\le\tau(d)/d$ for the comparison term and sum $1/d$ over $d\le D$ divisible by such $p^2$, obtaining $O(\log D\cdot D^{-\epsilon^2})$. This justifies the squarefree restriction without treating $\mu^2$ as completely multiplicative.

Theorem 2.12 now gives normalized coefficient $4e^{-\gamma}F^*_\eta(4\theta)$ after the Mertens factor and the vanishing sieve error. Send $X\to\infty$ before $\epsilon\downarrow0$, and then let $\eta\uparrow1/204$. In (4-12) the exceptional regions increase to their limiting regions and the integrands are bounded on these limiting compact closures. This follows also from the denominators below. Thus one can evaluate the limiting main term at $1/204$ without using a distribution theorem at a forbidden boundary. The printed estimate $F^*\le1.000081 F$ already yields $3.4002754$. The following more precise integral estimate is independent of that numerical bound.

## Bounding the exceptional regions

At the limiting value use $y_i=204x_i$ and $R_j=120-\sum_{i\le j}y_i$. The polytope inequalities are those in the display before (4-13) and in (4-13). In particular $y_1\ge\cdots\ge y_j$, and $\sum_{i<l} y_i+3y_l\le120$ at odd $l$. Boundaries of zero volume can be included. Equation (4-15) gives
$$
 K_{\rm lim}=3.4+\frac{J_4+J_6}{102},\qquad
 J_j=204^2\int_{P_j}\frac{dy_1\cdots dy_j}
 {\prod_{i=1}^j y_i\cdot R_j(R_j-1)}.
$$
Here $P_j$ denotes the rescaled region. The two arguments $R_j/y_j$, $(R_j-1)/y_j$ are positive and at most 3. For $j=4$ this follows by checking the vertices below. On $P_{6,1}$ the first four coordinates sum to at least 64 and $y_6\ge12$, giving $R_6\le32$. On $P_{6,2}$ their sum exceeds 78. In either six-coordinate case the fifth cubic condition implies $R_6\ge y_6\ge12$. Use the initial solution $sF(s)=2e^\gamma$ on $0<s\le3$, including positive arguments below 1.

### Four variables

The extra conditions are $y_1\le36,\ y_2+y_4\ge48$. The simplex vertices are
$$
 (24,24,24,24),\ (36,30,18,18),\ (36,36,12,12),\
 (36,36,16,12),\ (36,36,16,16).
$$
Indeed the five facets are $y_1=36,\ y_1=y_2,\ y_3=y_4,\ y_2+y_4=48,\ y_1+y_2+3y_3=120$. They imply $y_3\le24\le y_2$, so all the other constraints follow. The volume is 48 by the vertex determinant.

At each vertex append $R_4-1,R_4$ as the last two denominator factors. Use centers $b=(30,30,18,18,19,20)$. The six factors $L_i$ are affine on the simplex. Write $L_i=b_i(1-z_i)$, $|z_i|\le r=1/3$. Expand $\prod(1-z_i)^{-1}$ through total degree 24 in the barycentric coordinates. In `lichtman.py` the integer factor 3420 clears the denominators of all $z_i$ at the vertices. Multiplication by a reciprocal satisfies the recursion $G_{\rm new}=G_{\rm old}+z_iG_{\rm new}$ degree by degree. The mean of the barycentric monomial with exponents $\alpha_i$ of sum $n$ is $4!\prod\alpha_i!/(4+n)!$. The absolute omitted series is at most
$$
 \frac{\binom{30}{5}r^{25}}{1-(31/26)r},
$$
since the bound on degree $n$ is $\binom{n+5}5r^n$. Multiplying by $204^2\cdot48/\prod b_i$ gives $J_4<0.016896$.

### Six variables

On $P_{6,1}$ write $A=18-y_2,\ B=y_1-y_2,\ C=y_2-y_3,\ h=y_3-y_4$. All are nonnegative and $B\le2A,\ 3A+2C+h\le6$. Also $12\le y_6\le y_5\le18-A-C-h$. This change in the first four coordinates has absolute Jacobian 1. Dropping further restrictions gives a volume at most
$$
 \int_0^2\int_0^{(6-3A)/2}\int_0^{6-3A-2C}
 A(6-A-C-h)^2\,dh\,dC\,dA=183/5.
$$
With $v=y_2\in[16,18]$ use $(v-y_3)(v-y_4)\ge0$ and $y_2+y_3+y_4\ge48$ to see $\prod_{i=1}^4y_i\ge v^3(48-2v)\ge16^4$. For $a=y_5,b=y_6$ the first four coordinates sum to at most 72, giving $R_6\ge\max(a,48-a-b)$. Hence $abR_6(R_6-1)\ge61440$ on $12\le b\le a\le18$. On each side of $2a+b=48$ the lower product has a concave logarithm, so it suffices to check $(12,12),(18,12),(18,18),(16,16)$.

On $P_{6,2}$ put $h=18-y_4,\ A=y_1+y_4-48,\ B=y_2+y_3+y_4-48,\ t=(y_2-y_3)/2$. Again the absolute Jacobian is 1. All four are nonnegative. Set $\ell=6-h-B$. We have $0\le t\le h-\ell/2,\ \ell/2\le h\le6-\ell,\ 0\le A\le\ell,\ 0\le y_6-12\le y_5-12\le(\ell-A)/3$. This bounds the volume by
$$
 \int_0^4\frac{\ell^3(6-3\ell/2)^2}{108}\,d\ell=64/45.
$$
Here $y_1\ge30$ and $y_2y_3\ge256$. If $y_3<16$, use $y_2y_3\ge y_3(48-2y_3)\ge256$ on $[12,16]$, and otherwise use the ordering. Every remaining denominator factor is at least 12 except $R_6-1\ge11$.

Adding the two estimates, allowing overlap, yields
$$
 J_6\le204^2\left(\frac{183/5}{16^4\cdot61440}
        +\frac{64/45}{30\cdot256\cdot12^4\cdot11}\right).
$$
Together these give $K_{\rm lim}<3.40017$, as checked in the script.
