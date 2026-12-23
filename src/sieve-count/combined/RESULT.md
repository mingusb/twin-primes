# A proposed upper coefficient of 3.176883 for twin primes

Let
\[
 \pi_2(x)=\#\{p\le x:p,\ p+2\text{ prime}\},\qquad
 H(x)=2\prod_{\ell>2,\ \ell\text{ prime}}
     \left(1-\frac1{(\ell-1)^2}\right)\frac{x}{\log^2 x}.
\]
The analytic argument and rational computations in this folder give
\[
 \limsup_{x\to\infty}\frac{\pi_2(x)}{H(x)}<3.176883.
\]
This is a research result for review. The numerical inequalities have executable certificates. The analytic reductions are written mathematical arguments using the cited sieve and distribution theorems. They have not been formalized in Lean. The conclusion gives no lower bound for \(\pi_2(x)\).

## How to check it

All scripts use Python 3.10+ and its standard library. From this directory, the shortest check covers the final outward-rounded arithmetic. The middle check reevaluates the combination of the known-factor tables, the shifted prime terms, the two fourth-prefix corrections, and the final bound. The full check also regenerates the earlier rectangular sieve, the eight signed integrals, the hybrid price integrals, and every known-factor table entry.

~~~sh
python3 -B verify_final.py
python3 -B verify_final.py --ledger
python3 -B verify_final.py --all
~~~

The full check runs serially and may take tens of minutes. Keep this directory under fourth_gain, with ../baseline.py, ../gain.py, ../poly.py and the independent compensation routines ../simplex.py and ../patterns.py. The verification compares tables in memory and does not overwrite them.

The main written arguments are linked below.

* [Analytic transfers and source audit](ANALYTIC.md) covers the signed distribution estimates, support criteria, strict margins, and sources.
* [Original strip audit](AUDIT.md) gives the counting weights, the correspondence to PairLedger.lean, the full pair integral, the transfer to products, and the first version of the twofold formula. It records an earlier, weaker calculation at Ibarra's cuts.
* [The eight signed terms](EIGHT.md) replaces the quoted Mathematica values by a one-dimensional calculation and a rational polytope bound.
* [Known prime-factor prices](HYBRID.md) supplies upper bounds for shifted prime products and instructions for using the tables.
* [Negative triple improvements](FOURTH.md) gives the two contributions that replace \(Q_T\), and the sharper density used on the pair terms.
* [Earlier rectangular sieve](../README.md), [modulus factorization](../DISTRIBUTION.md), and [integration algorithms](../NUMERICS.md) give the common first-stage price 3.246034 and the numerical routines. The separate conclusions of that earlier note about Chen pairs play no role in this result.

## Counting inequality and changed cutoffs

Use the notation \(a=.12313,\ b=.163,\ \mu=.210,\ e=.002\), with successive cuts \(x^a,x^b,x^c,x^T,x^d\). The initial parameters in [Lichtman (7.12)](https://arxiv.org/pdf/2309.08522v1) and [Ibarra §9](https://doi.org/10.5281/zenodo.24545780) have
\[
 c_0=.211,\quad T_0=.24589,\quad d_0=.275 .
\]
We instead use
\[
 c=.210=\mu,\qquad T=.26231,\qquad d=.27420 .
\]
For each \(m=p+2\) with \(p\le x\) prime, use the weight \(U\) and repair \(V=(-U)_+\) of AUDIT.md at the **same new cuts**. Both vanish if \(m\) has a prime below \(x^a\). Since \(U+V\ge0\) and its value is 5 on every prime \(m\ge x^d\),
\[
 5\pi_2(x)\le \sum_{p\le x}(U+V)(p+2)+O(x^d).
\]
For the signed part \(U\), the first four terms are \(4S(a)+S(b)\) and three negative one-prime counts on \([a,d),[a,c),[a,T)\) at cutoff \(a\), with exponents as arguments. The fifth is the pair count on \(a\le u<t<c\) at cutoff \(a\), and the sixth is the pair count on \(a\le u<b,\ c\le t<T\) at cutoff \(a\). The seventh and eighth terms together count \(a\le u<b,\ u<t<c\) at cutoff \(u\). Their first, smaller prescribed factor must be the least prime factor. This follows directly from the four band multiplicities, with square divisibility treated in ANALYTIC.md. Expanding by Buchstab once for each large singleton and up to the negative triples on the smaller ranges gives precisely the eight integrals of Lichtman (7.4)–(7.8) with the levels of Pascadi (5.7)–(5.8). In particular there is no extra Wu subtraction. The case \(c=\mu\) is allowed by Lichtman Proposition 7.1 and just gives an empty outer interval for part of \(G_3,G_5,G_8\).

Let \(R_t=\min((1-t)/2,1-5t/2)\). Write \(G_*\) for the classical eight-term bound in units of \(H(x)\) at the initial cuts, equal to \(G/e^\gamma\) in EIGHT.md apart from its explicitly allowed auxiliary error. The changes in \(T,d\) to the signed cost sum to \(-2C\), where
\[
 C=\int_{T_0}^T\frac{\log((R_t-b)/b)}{t R_t}\,dt+
       \int_{d_0}^{d}\frac{\log((R_t-a)/a)}{t R_t}\,dt .
\]
The second integral is **negative** because \(d<d_0\). It is the lost lower-sieve singleton, and is included as a cost. For the first integral use the combined negative singleton and positive \(G_6\) term as in Ibarra (10.1). Throughout the change \(R_t>2b\) on the first segment and \(R_t>2a\) on the second. All relevant singleton indices lie in \((2,4)\) and the pair indices in \((1,3)\). In ledger.py, one subdivides each oriented segment into 16384 equal intervals. For positive orientation on \([l,h]\) use \(R_h\) in the logarithm and \(hR_l\) below. For negative orientation use \(R_l\) in the logarithm and \(lR_h\) below, then subtract that upper bound.

The change in \(c\) affects \(G_3,G_5,G_6,G_8\) only on \([\mu,c_0]\). On that range the formal \(G_6,G_8\) coefficients at the two cutoffs \(a,u\) agree because both have classical upper arguments in \([1,3]\). Their changes cancel. The former \(G_3,G_5\) contributions per \(dt\), in units of \(H(x)\), sum to
\[
 -\frac{2}{tR_t}\log\frac{R_t-a}{a}
 +\frac{2}{tR_t}\log\frac{t(R_t-a)}{a(R_t-t)}
 =\frac{2}{tR_t}\log\frac{t}{R_t-t}.
\]
Their removal changes the signed upper cost by the negative integral of this expression from \(c\) to \(c_0\). On the exceptional \(G_5\) part the reference subtraction has precisely the opposite change. To see this, at the initial \(c_0\) the extra charge for that part is bounded by
\[
 E_0=\int_{.2}^{c_0}
 \left(\frac{K_E\cdot .5616}{a}\log\frac{2t}{R_t}
 -\frac{2}{R_t}\log\frac{t}{R_t-t}\right)\frac{dt}{t}.
\]
Use \(K_E=3.234215\) from prices1.csv on \([.2,.211]\), and \(\omega\le .5616\) at the cofactor arguments in \([4,5]\). The difference of the switched majorant and the formal cost is positive throughout by the check in ledger.py. Consequently the whole exceptional charge **including the signed change in \(c\)** is bounded above by
\[
 E= E_0-\frac{K_E\cdot .5616}{a}
      \int_c^{c_0}\log\frac{2t}{R_t}\frac{dt}{t}.
\]
For \(E_0\) use the same upper rectangles as AUDIT.md, and for the subtraction use 2048 intervals with the logarithm at the left endpoint and the outside divisor at the right.

The full positive-pair correction is recomputed at the actual cuts. In the notation of (2) in AUDIT.md, the sharper step values of FOURTH.md give
\[
 J={\cal J}(\mu,d;a)+{\cal J}(\mu,c;a)+{\cal J}(\mu,T;b).
\]
In particular the middle term vanishes, and no correction is claimed for \(d<t\le d_0\). Use 8192 equal outer cells per nonempty term. On the \(t\)-ranges affected by the cut changes one has \(2t<D(t)\) since \(t\le .275<2/7\). The upper endpoints \(a,b\) for \(u\) satisfy \(2u<R_t\) on their respective ranges. The additional primes in the correction fit by the same strict inequalities checked in AUDIT.md.

All negative triple terms in the old eight-term expression involve \(t\le \mu\) or smaller upper cutoffs. Thus the changes to \(c,T,d\) leave the separate fourth-prefix calculation intact, up to null boundaries. No part of either \(Q_4\) or \(Q_{\rm two}\) has been removed by the changes above.


## Compensation and known-factor refinements

At the final cuts enumerate the vectors of prime counts in the five bands with endpoints \(a,b,c,T,d,1\). For a vector \(v\), write \(V(v)=(-U(v))_+\) and \(s=\sum_i v_i\). If the corresponding labelled exponent intervals are \(I_1,\ldots,I_s\), define
\[
 M=\sum_v\frac{V(v)}{\prod_i v_i!}
 \int_{\substack{t_j\in I_j\\ \sum_j t_j=1}}
 \frac{dt_1\cdots dt_{s-1}}{t_1\cdots t_s}.
\]
This is the full unsieved mass of [Ibarra (9.1)](https://doi.org/10.5281/zenodo.24545780), in units \(x/\log x\). The integral uses the last exponent as the dependent variable. All factors are included, even on branches with residual cofactor one. The labelled rectangles have the indicated factorial divisors because ordering within a band is immaterial. The script mass_credit.py enumerates \(2\le s\le 8\), since \(9a>1\), requiring the total lower and upper cuts to straddle 1. Every nonzero correction then has four or five factors and at least three of them in the first four bands. One factor alone cannot require payment.

Here are details of the exact arithmetic in the independent simplex.py routine. Put \(L_0=100000\). Use inclusion–exclusion at the upper ends of the labelled intervals. For the cone with lower endpoints \(a_i/L_0\), let \(z=L_0-\sum_i a_i\). Only \(z>0\) matters. Substitute \(t_i=(a_i+z u_i)/L_0\) with the \(u_i\) on the unit simplex. Write \(m_i=2a_i+z\) and choose \(N_i\) with \(m_i^{N_i}\ge10^{14} z^{N_i}\). The polynomial
\[
 P_i(u)=\sum_{j=0}^{N_i-1}z^j m_i^{N_i-1-j}(1-2u)^j
\]
satisfies
\[
 \frac{2L_0 P_i(u)}{m_i^{N_i}+z^{N_i}}\le\frac1{t_i}
 \le\frac{2L_0 P_i(u)}{m_i^{N_i}-z^{N_i}} .
\]
Indeed this is the finite geometric identity with ratio \(z(1-2u)/m_i\). Both bounds are positive. Integrate the polynomial product after including the Jacobian \((z/L_0)^{s-1}\). A monomial of multi-index \(k\) has integral \(\prod_i k_i!/(\sum_i k_i+s-1)!\). The routine multiplies each coefficient of degree \(j\) by \(j!\), convolves these arrays, and divides the resulting coefficients by the corresponding factorial of total degree plus \(s-1\). Floors and ceilings at scale \(10^{20}\) cover each cone and the final factorial divisors. Negative terms in inclusion–exclusion use opposite rounding endpoints. The result is \(M\le.192421369233\).

For every nonzero compensation vector, the uniform prime price is \(K_M=3.237328\) by [prices1.csv](prices1.csv). If any of the at least three counted factors has exponent \(\ge.14\), take it, using \([.14,.275]\). Otherwise the sum of two such exponents is in \([.246,.28]\). This is an eligible proper subproduct. The price therefore holds also on all five-factor configurations.

On the four-factor configurations the script improves this price cell by cell. Keep the last exponent dependent and split the other three into independent intervals of lengths at most .0005, in their prescribed bands. Keep a cell only if the whole range of \(t_4=1-t_1-t_2-t_3\) lies in its required band. For each of the four exponents and each of their six pair sums, take the worst applicable price throughout the coordinate range, then the best among these and \(K_M\). If the range leaves the table, the original 3.246034 is sufficient for that choice. Adding the independent lower and upper endpoints still encloses the sum of two coordinates when one is dependent. It is a conservative enlargement.

If \(K'\) is the selected price, \(u_i\) are the four upper coordinates, and the first three interval lengths are \(d_i\), this cell saves at least
\[
  \frac{V(v)}{\prod_jv_j!}\ (K_M-K')\
      \frac{d_1d_2d_3}{u_1u_2u_3u_4}.
\]
Indeed the density is bounded below by the reciprocal of the upper product. There is no need to assume constant prices across different labellings. For each labelling the product estimate acts on the corresponding labelled rectangle. Summing over all labels and then dividing by the factorials gives the required inequality. Cells that do not fit the fourth band and all five-prime products retain the original price. Rounding the nonnegative contributions down at scale \(10^{21}\) gives a saving \(\Delta_M\ge.002161393113\). Thus the payment cost \(P_M\) in units of \(H(x)\) satisfies
\[
 P_M\le3.237328 M-\Delta_M\le .620769693304 .
\]
The unrounded rational computation gives \(P_M\le.620769693300\). The slightly coarser endpoint follows directly from the displayed decimal bounds.

## Final comparison

The following entries summarize the certified bounds with independent outward rounding.

| contribution | bound |
|---|---:|
| \(G_*\) | \(\le15.430528360332\) |
| \(E\), including the signed \(c\)-change | \(\le.003450184851\) |
| \(C\), including both \(T,d\) | \(\ge.032613540979\) |
| \(J\) on the actual pair ranges | \(\ge.011307568449\) |
| \(Q_4\), level change | \(\ge.031272407291\) |
| \(Q_{\rm two}\), twofold saving at that level | \(\ge.009975512705\) |
| \(P_M\) from the separately rounded mass entries | \(\le.620769693304\) |

The terminal transfer is
\[
 \limsup_{x\to\infty}\frac{\pi_2(x)}{H(x)}
 \le \frac{G_*+E+P_M-2(C+J+Q_4+Q_{\rm two})}{5}+10^{-10}
 \le3.176882036028 <3.176883 .
\]
The spare \(10^{-10}\) also covers the harmless tiny-cutoff errors from changing levels in direct auxiliary terms. Every other error is \(o(H(x))\) or disappears in the indicated limits. This comparison uses only the price of the compensation for the new weight and the twofold switches explicitly priced in the signed terms. There is no cost or credit from the former higher terms of Wu's expansion.
