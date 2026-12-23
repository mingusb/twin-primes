# A fourth Buchstab step for the product of two large primes

This note proposes an estimate on products entering [the new calculations](../../PrimeWindows-Research.pdf). The earlier 3.189662 trial in [TWIN_COUNT.md](TWIN_COUNT.md) has been superseded by [Ibarra's Theorem D](https://doi.org/10.5281/zenodo.24545780). The comparison for the restricted count uses [Wei](https://doi.org/10.5281/zenodo.24591257). [Zhu](https://doi.org/10.5281/zenodo.24690767) reports a smaller two-factor price with parts of its proof deferred. [Zhu's update](https://doi.org/10.5281/zenodo.25366118) states a further threshold subject to its input (T). The table below records implications of the original Li input for reproducibility. No priority claim is made for those thresholds. See [SLICE.md](SLICE.md) for two independent mass calculations.

This is a research note with an exact numerical certificate. The analytic argument below uses external theorems. The Python checks cover the integrals and constant comparisons. They leave the analytic argument open to mathematical review.

## Statement and inputs

Write $C=2\prod_{p>2}(1-(p-1)^{-2})$, $H(x)=Cx/\log^2x$, and let $N_b(x)$ count primes $p\le x$ with $p+2=rq$, $q$ prime, $r=1$ or prime and $r\le q^b$. Let $M(x)$ count primes $p\le x$ with $\Omega(p+2)\le2$, with multiplicity in $\Omega$. For each fixed $2/3\le b\le1$ the bound derived here is

$$
 \limsup_{x\to\infty}\frac{M(x)-N_b(x)}{H(x)}
 \le 3.246034\log(1/b).
 \tag{1}
$$

Using [Runbo Li, *Mathematical Reports* 28 (78), 39–61 (2026), Theorem 1.3 and (5)–(7)](https://imar.ro/journals/Mathematical_Reports/Pdfs/2026/1_2/3.pdf), with [journal DOI](https://doi.org/10.59277/mrar.2026.28.78.1.2.39), as a theorem gives
$\liminf N_b(x)/H(x)\ge 1.2759+3.246034\log b$.

| $a=1+b$ | Strict lower bound for $\liminf N_b/H$ |
|---:|---:|
| 1.75 | 0.342074 |
| 1.675 | 0.0000703 |
| 1.67499 | 0.0000223 |
| 1.674986 | 0.0000030 |

For comparison [Jiamin Li and Jianya Liu, arXiv:2606.05224v2, Theorem 1.2 and §6.3](https://arxiv.org/pdf/2606.05224v2) give $0.036$ for $a=1.75$. The count in (1) allows two prime factors. The argument gives no positive lower bound for the twin primes alone. Any replacement $M(x)\ge(m+o(1))H(x)$ changes the first term of the last inequality to $m$. Li's theorem is the input about $M$. This note does not certify its proof. In particular no numerical value from his (49) or purported general distribution formula from his Lemma 2.4 is required to prove (1).

The distribution inputs for (1) come from [Alexandru Pascadi, arXiv:2505.00653v2](https://arxiv.org/pdf/2505.00653v2), Definition 4.3, Proposition 4.4, (4.15), Definition 5.1, Propositions 5.2 and 5.5 and Lemmas 5.6–5.8. These include a convolution estimate and elementary factorization results. The proof below gives the transfer to two primes and the additional four-factor choice. Theorem 5.4 itself is about primes. [James Maynard, arXiv:2006.07088, §§5 and 7](https://arxiv.org/pdf/2006.07088) supplies background for the Heath-Brown reduction and the case of two long divisor variables. The treatment here gives the two-variable argument for independent intervals. For the classical linear sieve use Friedlander and Iwaniec, *Opera de cribro*, ch. 12, especially (12.12)–(12.13). See also [Matomäki and Zuniga–Alterman, Lemma 2.5](https://doi.org/10.1017/S0305004125000258) for its normalization, and [J. D. Lichtman, §3](https://msp.org/ant/2025/19-1/ant-v19-n1-p01-s.pdf) for the ordinary Rosser supports.

Run the checks with Python 3.10 or later, using only the standard library.

```sh
python3 -B verify.py
```

The test run used about 40 seconds and 23 MB on one CPU. `poly.py` implements rational polytope operations. `baseline.py` and `gain.py` bound the two integrals. `verify.py` checks all four margins by rational bounds on logarithms. The numerical methods are described in [NUMERICS.md](NUMERICS.md). For the distribution details see [DISTRIBUTION.md](DISTRIBUTION.md).

## Reduction to a rectangular sieve

Put $Y=x+2$, $L=\log Y$, $\alpha=b/(1+b)$. The unwanted products are exactly $rq\le Y$, $r,q$ prime, $q^b<r\le q$, with $rq-2$ prime. Ordered factorization counts each product once. Discard $rq\le Y/L^4$, costing at most $Y/L^4$. On the remainder $r>(rq)^\alpha$ and $\alpha\ge 2/5$.

Use a disjoint multiplicative grid of ratio $1+L^{-4}$ on both prime variables. Take all rectangles meeting the region, enlarging only by keeping each whole cell. Rectangles within one index of the diagonal cost $O(Y/L^4+\sqrt{Y})$ by counting integer pairs with $q/r=1+O(L^{-4})$. For each remaining rectangle with upper endpoints $R,Q$, put $X=RQ$. Both prime variables exceed $X^{0.39}$ for sufficiently large $Y$, and $Y/L^4\le X\le Y(1+L^{-4})^2$. Let $\mathcal B$ consist of the $rq-2$ in the rectangle, initially without imposing their primality. For the product count it suffices to establish, uniformly on these rectangles,

$$
 \#\{n\in\mathcal B\mid n\ \mathrm{prime}\}
 \le (K+o(1))\, C|\mathcal B|/\log X
       +O_A(X/\log^A X), \qquad K=3.246034.
 \tag{2}
$$

Whenever auxiliary parameters tend to endpoints below, first fix them and prove (2) with their corresponding constant. Take the limsup over the outer count before passing to the endpoint. This permits any fixed power of the logarithm in the distribution estimates.

There are $O(L^{10})$ rectangles, so $A>13$ suffices. The prime number theorem with its classical error gives a uniform relative $o(1)$ on each interval of relative length $L^{-4}$ in this range. Thus the sum of $|\mathcal B|$ is bounded by $1+o(1)$ times the integral of $dr\,dq/(\log r\log q)$ over their union. Put $y=rq,\ u=\log r/\log y$. The measure becomes $dy\,du/((\log y)^2u(1-u))$. Throughout the union, $u\in[\alpha-O(L^{-5}),1/2+O(L^{-5})]$ and $y\le Y(1+L^{-4})^2$. Hence the sum is at most

$$
 \frac{Y}{L}\left(\int_{\alpha}^{1/2}\frac{du}{u(1-u)}+o(1)\right)
 =\frac{Y}{L}(\log(1/b)+o(1)).
$$
This proves (1) from (2). At $b=1$ the excluded set is empty.

## Sieve notation

Sieve by odd primes only. Write $e=1/500,\ c=1/5,\ D=5/8$. The letter $D$ denotes an exponent here. A prefix $d=p_1\cdots p_k$ consists of strictly decreasing primes, with exponents $t_i=\log p_i/\log X$. Write $h_k=\sum t_i$. In $S_d(z)$ count those $n\in\mathcal B$ divisible by $d$ for which $n/d$ has no odd prime divisor less than $X^z$. Always $z\le t_k$ when $k>0$. The unsieved main term is $|\mathcal B|/\varphi(d)$, since every prime in a modulus here is below both product factors. For $z\ge e$ fixed, the usual local product is

$$
 V(X^z)=\prod_{2<p<X^z}(1-1/(p-1))
          \sim Ce^{-\gamma}/(z\log X).
$$

Use the ordinary Rosser–Iwaniec linear sieve on each residual sequence, at level $X^\theta/d$, where $\theta$ is a total exponent chosen on a small fixed prefix cell. With $s=(\theta-h_k)/z$ the upper and lower main terms after division by $C|\mathcal B|/\log X$ are respectively
$e^{-\gamma}F(s)/(z\varphi(d))$ and $e^{-\gamma}f(s)/(z\varphi(d))$, up to relative-scale $o(1)/(z\varphi(d))$. Use the upper formula for $s>1$, the lower one for $s>2$, and zero as the trivial lower bound elsewhere. Keep the signed sieve remainders and sum them over prefixes. Their bound for each fixed collection of cells is given in [DISTRIBUTION.md](DISTRIBUTION.md). The PNT or Mertens estimate turns $\sum 1/\varphi(d)$ into $\prod_i dt_i/t_i$. The sieve functions satisfy

$$
 sF(s)=2e^\gamma\ (0<s\le3),\qquad sf(s)=0\ (s\le 2),\qquad
 (sF)'=f(s-1)\ (s>1),\quad (sf)'=F(s-1)\ (s>2).
$$

In particular for $P=F$ or $f$ and opposite function $Q$,
$$
 \frac{d}{dz}\frac{P(\lambda/z)}z
 =-\frac{Q((\lambda-z)/z)}{z^2}
$$
when the applicable differential equation holds.

## Three prescribed prime factors

Work initially with a fixed $c'<c$ close to $c$. Buchstab's identity three times gives

$$
 S_1(c')=S_1(e)-\sum_t S_{p_t}(e)
          +\sum_{t>u} S_{p_t p_u}(e)
          -\sum_{t>u>v} S_{p_t p_u p_v}(v),
 \qquad e\le v<u<t<c'.
$$
Here $p_t$ denotes a prime with exponent $t$, and each sum has the indicated factors in $[X^e,X^{c'})$. The first term bounds the prime count when used on the left, since the elements of the rectangle are comparable to $X$.

For the first three terms use respectively upper, lower and upper bounds at a common total exponent $\theta_*$ strictly between $\max(0.59,3c')$ and $0.6$. The first $k=0,1,2$ factors and the signed residual weights then satisfy the full upper Rosser support. Every index $s$ at the cutoff $e$ is $>90$. Replacing $\theta_*$ by $D=5/8$ in these main terms alone costs less than $10^{-12}$ in the normalized constant.

Indeed $s(F-f)/(2e^\gamma)=\rho(s-1)$ for $s\ge1$, directly from the equations and the Dickman function with $\rho=1$ on $[0,1]$ and $y\rho'(y)=-\rho(y-1)$ above 1. The identity $y\rho(y)=\int_{y-1}^y\rho(t)\,dt$ gives positivity and $\rho(y)\le 1/\lfloor y\rfloor!$. Also $F$ decreases and $f$ increases. To see this from the equations, at a first potential failure of monotonicity the positive gap $F(s)>f(s)$ and the earlier monotonicities imply $F(s)>f(s-1)$ and $F(s-1)>f(s)$. Hence both derivatives retain their strict signs above the initial segments. Thus either replacement changes a function value by at most $2e^\gamma/(90\cdot89!)$. Integrating over up to two prefix factors costs at most $500(1+5+12)$, since $\log 100<4.8$.

For $h=t+u+v$, define
$$
 C_*(y)=\min((1+y)/2,1-3y/2).
$$
Let $A=A(t,u,v)$ be the maximum of the following quantities.

* $(1+t)/2,\ C_*(t+u),\ C_*(h)$.
* $\min((5-3v)/8,1-2u)$.
* $C_*(t+v)$ if $C_*(t+v)\ge t+2u+v$.
* $C_*(u+v)$ if $C_*(u+v)\ge2t+u+v$.

This is the almost-everywhere limit of Pascadi (5.8) for $0<v<u<t<1/5$. The term with $1-2t$ is dominated by the term with $1-2u$, and a cutoff testing against $(1+t)/2$ can be dropped inside that maximum. All selected levels are approached with strict slack on the interiors of the corresponding cells.

Use the trivial lower bound zero on the negative triple term when $A\le h+2v$. On the other triples first consider the lower sieve at total exponent $A$. To compute this baseline, replace its $f((A-h)/v)$ by $f((D-h)/v)$ and add the difference back. The three integrated identities above collapse the expression with level $D$ to $e^{-\gamma}F(D/c')/c'$. They apply because $D/c'>3$, $(D-t)/u>2$, and $(D-t-u)/v>1$. Passing to $c'\uparrow c$, define the baseline constant
$$
 K_0=\frac{F(D/c)}{c e^\gamma}
 +\int_{e\le v\le u\le t\le c}
 \frac{f((D-h)/v)-f((A-h)/v)}{e^\gamma t u v^2}\,dt\,du\,dv.
 \tag{3}
$$
This expression retains the zero lower bound when $A\le h+2v$. In particular $D$ here is a comparison parameter. No distribution result at level exactly $5/8$ is being invoked.

## Fourth step

On active triples $A>h+2v$, expand the triple count once more, exactly, as $S_{p_t p_u p_v}(e)-\sum_{e\le w<v}S_{p_t p_u p_v p_w}(w)$. Its first term gets a lower sieve at level $A$. The fourth-prefix terms enter the final upper bound with positive sign. Using the same total exponent $A$ on them would give the previous main term exactly, by integrating the equation for $f$. They have $s=(A-h-w)/w>1$. We may increase some of their levels as follows.

For each choice $S$ in
$$
 \{t+w,\ u+v+w,\ u+w,\ t+u+w,\ t+v+w\},
$$
write $a_1>\cdots>a_j$ for the remaining exponents in decreasing order. Use $C_*(S)$ as a candidate only when
$$
 S+\sum_{i<k}a_i+2a_k\le C_*(S)\quad(1\le k\le j).
 \tag{4}
$$
Let $B$ be the maximum of $A$ and the eligible candidates. [DISTRIBUTION.md](DISTRIBUTION.md) proves that each candidate which raises the level can be used with arbitrarily small strict losses away from the boundary. In particular (4) is tested at the candidate level. An integration variable between $A$ and $B$ in the formula below does not need to be an admissible sieve level.

After replacing $A$ by $B$ in the fourth-prefix main term the saving is
$$
 \int_{\substack{e\le w\le v\le u\le t\le c\\ A>h+2v}}
 \frac{F((A-h-w)/w)-F((B-h-w)/w)}
      {e^\gamma t u v w^2}\,dt\,du\,dv\,dw.
 \tag{5}
$$
The integrand is nonnegative. With $J(s)=-s^2 F'(s)/(2e^\gamma)$, drop the portion with $r/w>5$ to obtain the smaller saving
$$
 \Delta=\int_{\substack{e\le w\le v\le u\le t\le c,\ w\le r\le 5w\\
                    h+2v<A<h+w+r\le B}}
 \frac{2J(r/w)}{t u v w r^2}\,dt\,du\,dv\,dw\,dr.
 \tag{6}
$$

All limiting statements can be implemented with finite grids. Fix $c'$, shrink the active triple set by excluding small neighborhoods of the finitely many defining hyperplanes and use the trivial lower bound on the excluded triples. Use a constant exponent slightly below $A$ on each retained triple cell, for both the first and the fallback fourth terms. Use the better candidates only on fourth cells compactly inside their regions with slack in (4). On all remaining fourth cells use the fallback level, including cells meeting $w=v$, with the actual order imposed on the primes. The ordering and the actual cutoff $X^w=p_w$ remain exact. First send $X$ to infinity, then refine the grids, remove the neighborhoods and losses, and let $c'\uparrow c$. The denominators stay bounded away from zero, all discontinuity sets are null, and the limiting integrated ratios follow by dominated convergence. No uniformity in the chosen grid sizes is needed.

The arithmetic checks give $K_0<3.265636119$ and $\Delta>0.0196025416$. Thus $K_0-\Delta+10^{-12}<3.246034$, proving (2) with that constant.
