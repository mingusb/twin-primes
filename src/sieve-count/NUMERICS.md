# Numerical certificate

All bounds below use integers and rational numbers. The script `verify.py` uses assertions, so it refuses to run under Python optimization. Equation numbers refer to [README.md](README.md). Script variables named A and B can refer to local numerical quantities independently of the sieve levels $A,B$ in the main note.

## Geometry shared by both integrals

Use homogeneous integer vertices $p=(a_1,\ldots,a_d,b)$, $b>0$, representing $a_i/b$. Linear tests are integer dot products. Each vertex carries the set of tight supporting planes. A cut partitions a convex polytope into its positive and negative parts, ignoring zero volume boundaries. New vertices are exactly the intersections of the cut with edges crossing it. Distinct vertices form an edge if and only if their common tight planes contain no other vertex, since these planes define their smallest common face. An edge shares at least $d-1$ such planes. These tests allow redundant inequalities. A cut with both signs gives full-dimensional children. Cuts without a sign change require no subdivision.

In `poly.py`, `partition` handles a conjunction of linear tests, with the complement partitioned by the first failure. `union` does the same for a list of conjunctions by the first success. `level(x,y,one)` gives the two tests for $C_*(x)\ge y$. `q3(t,u,v,y,one)` implements $A\ge y$ by the six alternatives of the main note. All tests are applied to equalities only on sets of measure zero. In particular the extra conditions on $S$ in (4) are tested against $C_*(S)$.

For a full-dimensional polytope take one vertex and recursively cone over its nonincident facets. Duplicate faces are skipped. Extra lower-dimensional intersections of the defining planes give only zero determinants and are discarded. For a $d$-simplex with vertex rows $p_i$, the affine volume is
$$
 \frac{|\det(p_i)|}{d!\prod_i b_i}.
$$
Absolute determinants use integer Bareiss elimination with divisibility checked at each step. This triangulation and all intersections work with the exact vertices throughout.

## Sieve derivatives

Write
$$
 J(s)=-s^2F'(s)/(2e^\gamma),\qquad U(s)=s^2 f'(s)/(2e^\gamma).
$$
Here $U(2)$ means the right-hand value 2. We have $J(s)=1$ on $[1,3]$. The equations give
$$
 J'(s)=-\frac{s}{(s-1)^2}U(s-1)\quad(s>3),
 \qquad U'(s)=-\frac{s}{(s-1)^2}J(s-1)\quad(s>2).
 \tag{13}
$$
Positivity follows from monotonicity of the sieve functions. Consequently $J,U$ decrease and are convex on $[3,\infty)$, $[2,\infty)$, respectively. Between 2 and 4,
$U(s)=s/(s-1)-\log(s-1)$.
For $3\le s\le5$ put $z=(s-3)/(s-1)$. Then
$$
 \begin{aligned}
 I(z)&=\int_2^{s-1}\frac{\log(y-1)}y\,dy
 =\sum_{i,j\ge0}\frac{2 z^{2i+j+2}}{(2i+1)(2i+j+2)},\\
 \frac{sF(s)}{2e^\gamma}&=1+I(z),\\
 J(s)&=1+I(z)-(3-z)\sum_{i\ge0}\frac{z^{2i+1}}{2i+1}.
 \end{aligned}
 \tag{14}
$$
Use $a=(y-2)/y$, so $dy/y=da/(1-a)$ and $\log(y-1)=2\operatorname{atanh}(a)$. The sum over $i\ge m$ in the last series is at most $z^{2m+1}/((2m+1)(1-z^2))$. The remainder of $I$ after $i,j<m$ is at most $2z^2(z^{2m}+z^m)/((1-z^2)(1-z))$. These are plain geometric bounds.

## Upper certificate for (3)

The first term of (3) is $(16/5)(1+I(1/17))$. `first_term` uses (14) with $m=12$. For the second term set $r=\ell-h$, where $\ell$ is the integrated level between $A$ and $D$. Differentiating $f$, which vanishes through index 2, gives the four-dimensional integral
$$
 \int_{\substack{e\le v\le u\le t\le c\\ 2v\le r,\ A< h+r\le D}}
 \frac{2U(r/v)}{tuvr^2}\,dt\,du\,dv\,dr.
 \tag{15}
$$
The initial polytope in `baseline.cells` is the product of the ordered unit simplex $0\le v\le u\le t\le1$ and the interval $0\le r-2v\le1$. Cut by $t\le c,\ v\ge e,\ h+r\le D$, then keep the complement of $A\ge h+r$. The tail with $r/v\ge k=11$ is at most
$$
 \frac{2U(k)}{k}\int_e^c \frac{dv}{v^2}
 \int_{v\le u\le t\le c}\frac{dt\,du}{tu}
 < 2\cdot500\cdot12\,U(k)/k.
$$
The logarithmic comparison $\log(100)<4.8$ is checked in the driver script.

### Upper values of $U$

The function `tables` encloses $J,U$ on the mesh of step $h_0=1/n,\ n=2^{15}$. Integrate (13) from 3 or 2 with composite trapezoids of the positive integrands. The one-unit delay means the previously enclosed endpoint values suffice. Both integrands are decreasing and convex, with the integrand for $U$ treated separately on $[2,4]$ and $[4,\infty)$. This follows from the product rule for positive decreasing convex functions, since $J$ is constant to the left of 3.

For a convex function $g$, the excess of the trapezoidal estimate over the integral is at most $h_0^2(g'_{\rm end}-g'_{\rm start})/8$ on each smooth piece. This follows by integrating its second derivative against the single-panel kernel $(x-a)(b-x)/2$. For $J$'s integrand the initial derivative at $3+$ is $-5/2$. For $U$'s integrand, the initial derivatives at $2+$ and $4+$ are $-3$ and $-5/27-2/3$. Thus $h_0^2$ bounds the total error for either integral up to any mesh endpoint. The piece boundaries lie on mesh points.

The scale is $W=10^{18}$. The trapezoidal endpoint term including $h_0$, before the factor $1/2$, is $j/(j-n)^2$ times the delayed value at index $j-n$. Use floors and ceilings on the scaled lower and upper values. Subtract half the upper sum rounded up for a lower bound, clipping below at zero. Subtract half the lower sum rounded down and add $\lceil W/n^2\rceil$ for the upper bound. Only a cyclic buffer of length $n+1$ is needed. Store the endpoints at step $1/32$. At 11 the computed upper bound is $2624493915/10^{18}$.

### Exact simplex majorants

Split (15) at every multiple of $1/32$ of $r/v$ between 2 and 11. On each simplex make the projective change
$T=t/v,\ L=u/v,\ R=r/v,\ Z=1/v$.
This maps the simplex to a simplex, exchanging the homogeneous denominator and the $v$ coordinate. Its volume is $|\det(p_i)|/(24\prod_i p_{i,v})$. The Jacobian of the inverse map is $v^5$ in absolute value. The transformed integrand is $2U(R)/(T L R^2)$.

The function $U(R)/R^2$ is convex. Its chord over the strip is an upper bound. Round each endpoint up at scale $W$, and evaluate the chord on the simplex vertices, rounding up again. Denote these scaled integer values by $L_i$. With barycentric coordinates $\lambda_i$ this gives the affine majorant $\sum L_i\lambda_i/W$.

To bound $1/(TL)$, take $t_0,\ u_0$ the vertex minima of $T,L$. Choose an integer $B\ge2$ bounding both $T/t_0$ and $L/u_0$ from above. For $x\in[1,B]$ put $z=(B+1-2x)/(B-1)$, $z_0=(B+1)/(B-1)$. Let $T_d$ denote a Chebyshev polynomial of the first kind. The polynomial
$$
 P(z)=\left(\frac{2(T_d(z_0)-T_d(z))}
 {(B-1)(T_d(z_0)-1)(z_0-z)}\right)^2
$$
majorizes $1/x^2$, since $T_d(z_0)>1$ and $T_d(z)\le1$ on $[-1,1]$. The division is exact in the polynomial ring. The choice of $d\ge1$ affects sharpness alone. Round each vertex value of $z$ upwards to a multiple of $1/M$, $M=10^6$, for both $x=T/t_0$ and $x=L/u_0$. These rounded values remain in $[-1,1]$, giving decreased positive $x$'s. Denote their scaled coordinates by $a_i,b_i$.

Use $1/(xy)=\int_0^1(\xi x+(1-\xi)y)^{-2}\,d\xi$. Since $z$ is affine, the upper bound for the product reciprocal, after multiplication by $t_0u_0$, is
$$
 \sum_k \frac{P_k}{(k+1)M^k}
 \sum_{j=0}^k\left(\sum_i a_i\lambda_i\right)^j
             \left(\sum_i b_i\lambda_i\right)^{k-j}.
$$
Here $P_k$ are the ordinary polynomial coefficients. All subsequent operations, including terms of either sign, are exact.

For the weighted average on a 4-simplex define $D_i=1-a_i X-b_iY$ and
$$
 G(X,Y)=\prod_i D_i^{-1}\sum_i L_i D_i^{-1}.
$$
The normalized integral of the monomial with powers $j,k-j$ above times $\sum_i L_i\lambda_i$ equals
$$
 \frac{4!\,j!(k-j)!}{(k+5)!}\,[X^jY^{k-j}]G(X,Y).
$$
This follows from the simplex moment formula
$\mathbb E\prod_i\lambda_i^{n_i}=4!\prod_i n_i!/(4+\sum_i n_i)!$.
The function `moments` maintains $F=\prod D_i^{-1}$ and $G$ by updating $F\leftarrow F/D_i,\ G\leftarrow(G+L_iF)/D_i$ with the updated $F$. Its integer coefficients and the scaled polynomial coefficients give the integral above without any floating-point arithmetic. Multiply by $2/(Wt_0u_0)$ and by the volume, rounding the result up to a multiple of $10^{-20}$ on each simplex. The 21,255 simplices and the two additional terms give $K_0<3.265636119$.

## Lower certificate for (6)

The initial simplex in `gain.cells` is $0\le w\le v\le u\le t\le1/5,\ w\le r\le5w$. Its vertices are the origin, the three vertices with the first one, two or three entries equal to $1/5$ and the rest zero, and the two vertices with $t=u=v=w=1/5,\ r=w$ or $5w$. Cut by $w\ge e,\ h+w+r\ge h+2v$, take the union of the five candidate tests and then impose $A<h+w+r$ and $A\ge h+2v$. Boundaries have zero volume. This is precisely the region of (6).

First consider $1\le r/w\le3$, where $J=1$. The function $2/(tuvwr^2)$ is log-convex, hence convex on the positive orthant. On each 5-simplex multiply its value at the barycenter by the volume to get a lower bound. The code bisects a selected edge four times recursively before doing this. The choice of edge affects sharpness alone. If $p,q$ have homogeneous denominators $b_p,b_q$, their midpoint can be represented by $b_qp+b_pq$. Replacing $p$ by this point multiplies the absolute determinant by $b_q$ and similarly for $q$. Each integral contribution is rounded down at scale $10^{20}$.

For $3\le r/w\le5$ split into strips of width $1/8$ in that ratio. At the midpoint $s$ of a strip, take the tangent to $J$. It is a lower bound by convexity. The magnitude of the slope is
$$
 d=\frac{s}{(s-1)^2}\left(\frac{s-1}{s-2}-\log(s-2)\right).
$$
Use (14) with 18 terms of the logarithm series and 18 by 32 terms of the integral series to get a lower bound $J_-$. Use the same logarithm expansion with its tail for $d_-\le d\le d_+$. At scale $P=10^{10}$, set
$$
 a=\lfloor P(J_-+s d_-)\rfloor,\qquad b=1+\lfloor P d_+\rfloor.
$$
The code checks nonnegativity up to the right endpoint. Thus $0\le(a-bR)/P\le J(R)$ on the strip.

The resulting integrand majorized by the true integrand is
$$
 \frac{aw-br}{P}\cdot\frac{2}{tuv\,w^2 r^2}.
$$
Use Jensen's inequality on the second, convex, factor for the measure with affine density $m=aw-br$. If the vertices in ordinary coordinates are $x_i$, write $m_i=m(x_i)$, $M_0=\sum_i m_i$. The average density and the weighted center are
$$
 \frac{M_0}{6},\qquad \frac{\sum_i x_i(M_0+m_i)}{7 M_0}.
$$
These follow from first and second simplex moments. The routine `weighted_jensen` evaluates the volume times the average density times the convex factor at that center, before division by $P$. It rounds this quantity down at scale $10^{20}$.

The 22,637 original nondegenerate simplices before optional bisections give
$$
 \Delta\ \ge\
 \frac{4900635410997019984269437693}{250000000000000000000000000000}
 >0.0196025416.
$$

## Last comparisons

The driver checks (3) and (6) against the displayed decimal rational bounds and adds the small error for the first three terms. For $0<b<1$, put $z=(1-b)/(1+b)$. Then
$$
 \log(1/b)
 \le2\left(\sum_{i=0}^{79}\frac{z^{2i+1}}{2i+1}
      +\frac{z^{161}}{161(1-z^2)}\right).
$$
This supplies strict rational comparisons for all margins in the main note.
