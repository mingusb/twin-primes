# Independent enclosure of the switched mass

[Ibarra, §§8–10, equation (9.1)](https://doi.org/10.5281/zenodo.24545780)
charges a product by the negative part of its integer score, with multiplicities.
We keep the cuts $(.12313,.163,.211,.264,.275,1)$ and compare two ways of
integrating every charged pattern. [PairSplit](../PairSplit.lean) proves the
score identity used to isolate the extra pair range.
[PairSource](../PairSource.lean) gives the implications of the analytic estimates.

Run `python3 -B sieve-count/check_strips.py` at the repository root. The
[output](../evidence/pair_strips.json) gives 43 independent comparisons.
A row's quantity is its mass before multiplication by its integer charge.
Both enclosures verify

$$
0.195338893221<M<0.195338893222 .
$$

The first method uses moments of a simplex as in [the original calculation](TWIN_COUNT.md).
The second uses a recurrence in the number of factors. The code for the
second method does not import the first. Both methods use the same published weight.

## Recurrence

Scale exponents by $D=100000$. Replace each band by the difference of two
lower bounds using inclusion and exclusion. For one resulting list of
lower endpoints $L=(\ell_1,\ldots,\ell_s)$, put $x=D-\sum\ell_i$.
If the admissible region has empty interior its contribution is zero.
Otherwise put

$$
Q_L(x)=\int_{\substack{y_i\ge0\\\sum y_i=x}}
\frac{dy_1\cdots dy_{s-1}}{\prod_i(\ell_i+y_i)},\qquad
B_L(x)=(x+\sum_i\ell_i)Q_L(x).
$$

At the indicated $x$, $B_L$ is the unscaled integral. The factor $D$
cancels the difference between the number of denominators and differentials.
For a singleton $B_L=1$. For larger lists, writing the numerator as the
sum of all denominator factors and cancelling one factor at a time gives

$$
B_L(x)=\sum_i\int_0^x Q_{L\setminus i}(v)\,dv.
$$

Here $L\setminus i$ deletes one labelled occurrence. Let $\lambda=12313$,
$z=x/(x+\lambda)$, and $S_i=\sum_{j\ne i}\ell_j$. In the new variable,

$$
\frac{dB_L}{dz}=\sum_i
\frac{\lambda B_{L\setminus i}}{(1-z)(S_i-(S_i-\lambda)z)}.
$$

All series coefficients are nonnegative. Each multiplier is bounded
coefficient by coefficient by $(1-z)^{-2}$. Induction and differentiation of
the comparison series give $B_L\preceq s(z/(1-z))^{s-1}$. At $h=9/10$ this
is at most $s9^{s-1}$. At every nonzero integration point $0<z<2/3$.
Thus terms of degree at least 184 contribute at most
$s9^{s-1}(z/h)^{184}$. The script uses integer arithmetic with outward
rounding in units of $10^{-38}$, including at each division and polynomial
evaluation. After alternating the labelled contributions, divide by the
product of the factorials of the band counts.

## Scope

Ibarra's upper bound $0.195422655864$ suffices for the first calculation
in the paper. The tighter value would give $3.186387$ under the same
distribution hypotheses and the rectangle correction. The arithmetic
does not establish any distribution hypothesis. Neither estimate gives
a positive lower bound on the number of twins.
