# Quantitative links between the two tables

The calculations below are proposed transfers unless a local theorem is named as already present. The unresolved 154 test requires a weight bound on the same isolated, rough starts. None of the cited count bounds supplies that weight.

## E17, I10, I11, I13, I20 and I21

[Allahyar and Yianni, Proposition 2.2](https://hexagonmath.org/pdf/2612.00427v2#page=2) charge distant pairs to a weighted count. Their conditional application uses a different tuple. For the 34 marks use S = Flanks.starts, tolerance t = 7×10⁻¹⁴, and the existing smooth witness g with cap U off B. Summing (18731g−18730y)² ≥ 0 gives

    charge ≤ (18731/18730)(t + U |S|) + 18731t.

Consequently any count ceiling C with UC ≤ 24.55698565 ppm suffices given the remaining witness and recurrence hypotheses. This deduction now appears in GapSmoothBill.Witness.from_count and GapSlotLimit.solve_budget. The same inequality allows replacing U|S| by the actual g energy on S ∖ B.

**Alternative signed criterion.** Restrict to D = S ∩ Trial.pairs under the GapOutside.retained hypotheses. Keep 2 Trial.t − Trial.w ≤ Trial.t on D. On the complement among pairs, GapBorder.compare charges at most 1.013366659 y². The complement costs at most 6t in y energy by GapOutside.lower_on_rest. GapResolved.bill with this split gives

    ∑_{i∈D} ρᵢ Trial.tᵢ ≥ floorP − capNew − 2ε − 6t·1.013366659 > 24.8878879 ppm.

This lower bound also holds for the retained (y−v)² energy by GapEndpointPrice.signed. Both targets differ from I10's unmasked square.

**Sieve both prime endpoints deeper.** On each I20 progression keep every marked residue excluded for 156 < p ≤ Z. For Z < p ≤ Y < x retain just the two endpoint exclusions. Both endpoints exceed Y by the band condition. Use progression steps coprime to all p > 156. Write W(T) = ∏_{156<p≤T}(1−1/p). The exact normalized log moment over the powerset is ∑ ν(p) log(p)/p by factoring the sum over subsets containing p, where ν counts excluded residues. This two-depth method occurs in [Pineda Montoya et al., proof of Lemma 3.2, p. 10](https://arxiv.org/pdf/2611.40082#page=10).

[Rosser and Schoenfeld, p. 70, (3.24)](https://denisevellachemla.eu/Rosser-Schoenfeld-1962.pdf#page=7) bounds the moment by 32 log Z + 2 log Y. Thus M = Z⁶⁴ Y⁴ retains at least half the denominator. Adapt GapGuardMass.member, first_moment, half and upper to obtain, per progression of length L,

    |S| ≤ 2L W(Z)^32 W(Y)^2 + 4 M^4.

For Z ≍ x^β with 0 < β < 1/2240 and Y ≍ x^(1/19), 256β + 16/19 < 1. Compared with equal depth, the leading coefficient from applying the same Euler bound twice falls by a factor above (2240/19)². Keep every progression's remainder. An alternative using only SmoothCost.harmonic and positivity of Λ gives ∑_{p≤T} log(p)/p ≤ 1.05 log T for T ≥ 2^182, allowing M = Z⁶⁸ Y⁵ and Y ≍ x^(1/23). [Kobayashi, (1.2)](https://doi.org/10.3792/pja/1195519484) gives the stronger independent large-sieve option (L + 2M²)/amount, with an external theorem needed.

**Improve the Euler coefficient.** [Rosser and Schoenfeld, (3.26)](https://denisevellachemla.eu/Rosser-Schoenfeld-1962.pdf#page=7) bounds the all-prime product times log T by exp(−γ)(1 + 1/(2 log²T)) for T > 1. SieveGamma.exp_floor gives the weaker upper bound 1/1.781 for T ≥ 2^161. At dimension 34 this improves the original harmonic leading coefficient by over 333,098,948. An eventual version follows from the staged AnalyticNumberTheory.Mertens.primeProduct_mertens_nat in ../sieve-references/goldbach-lean/AnalyticNumberTheory/Mertens/Theorems.lean. The Mathlib revisions differ and I have not checked a port.

**An elementary replacement for the fourth-power error.** In GapGuardSquare.row_pair bound the incomplete part by the sum of absolute values over one period. Apply GapGuard.complete's residue_sum to |cross|. A prime in the symmetric difference contributes 2ν and one in the intersection contributes ν+ν²/(p−ν) ≤ 2ν. Each pair therefore costs at most 70 to the power |S∪T|. The total error in square is at most

    (∑_{S in pool} 70^|S|)² ≤ M² H_M^140,     H_M = ∑_{1≤d≤M} 1/d.

Color each prime in S with one of 70 colors. Record the 70 products dᵢ of primes in each color, using 1 for an empty color. Unique factorization makes this injective and ∏dᵢ ≤ M. Give each tuple weight M/∏dᵢ ≥ 1 and sum over all tuples in [1,M]^70 to get M H_M^70. This derivation needs Lean lemmas for the absolute period and the injection. It permits 128β + 8 log(Y)/log(x) bounded strictly below 1 under (3.24), with the same main term.

## E17, I10 and I12

For the actual symmetric product profile in Guide AI, decompose by the commuting coordinate averages as in [Guţă and Butucea, Theorem 2.5](https://arxiv.org/pdf/1004.2452#page=5). Group squared projection masses wᵣ by r coordinates constant, using the original unnormalized norm. With B the mass per coordinate, I = ∑wᵣ, J = B∑rwᵣ and 1122R = B²∑r(r−1)wᵣ. Since (r−4)(r−5) ≥ 0 at integer r,

    1122R ≥ 8BJ − 20B²I.

Substitute the GapTraceCost I and J bounds, then minimize on .22 ≤ B ≤ .23602687. This yields 8R > .00557852658. The decomposition requires more than the abstract Marginals hypotheses. After rescaling each of the k coordinates from unit length to physical length ρ, I takes a factor ρ^k and the double-erasure squared integral takes ρ^(k+2). This absorbs the numerator factor ρ² in [Qiu, §2, (3)](https://hexagonmath.org/pdf/2612.03246v1#page=3). The mixed capacity (1−θ)(σ−t)²/2 + θ(τ−t)₊ is ≤ (1+θ)/8 for 0 ≤ t ≤ .2866 < σ < 1/2, τ < 1/4 and one common 0 < θ < 1. A full-trace lift then costs more than .00278926329. Qiu is an AI-generated methods note. The obstruction concerns full trace preservation only.

## E22, E23, E24 and I15

For prime p with p+2 = rq ≤ N, r and q prime and r ≤ q^b, fix 2/3 < b < 1. Let E_b count composites rq passing bases 2 and 3. The following strengthening is a derivation using [Pineda Montoya, Rúa Muñoz, Porras Barrera and Gallego González, Lemmas 3.1–3.3, Proposition 3.4 and Theorem 3.5](https://arxiv.org/pdf/2611.40082#page=11). Put δ = 1−(1+log log 2)/log 2.

    E_b ≪ N^((b+1/3)/(1+b)) / ((log N)^(3+δ/3) √(log log N)).

In dyadic boxes r ≍ P, q ≍ Q let h be the order of the subgroup generated by 2 and 3 modulo q. PartnerTransfer gives h | r−1. Choose 2/3 < θ < η < b. For P ≥ Q^η and h ≤ Q^θ, sieve r = 1+kh and p = q−2+qhk for k ≤ 2P/h. Each prime ℓ ≥ 5 coprime to qh excludes two distinct classes. The GapGuardMass argument with depth (P/h)^(1/2000) costs O((P/h)(h/φ(h))²/log²Q). In Proposition 3.4's proof take exponent 8 in Lemma 3.2 and Hölder exponent 4. With F = Q/((log Q)^δ (log log Q)^(3/2)), each central h ≍ D block of ∑(h/φ(h))²/h costs O(F^(1/4) min(D^(3/2),F)^(3/4)/(D log Q)). Summation gives O(F^(1/3)/log Q). The outer blocks still save a power. The cases h > Q^θ and P < Q^η cost O(PQ^(1−θ)) and O(PQ^(1/3)) respectively by elementary counting and (5). Sum geometrically at Q = N^(1/(1+b)). Dropping the sieve on p loses one logarithm and permits direct use of Proposition 3.4. The preprint’s choice η = 5/6 in the rectangular estimate cannot cover b = 3/4.

## E22, E23 and ExactRange

[Konyagin and Pomerance, Theorem 2.1](https://math.dartmouth.edu/~carlp/PDF/110.pdf#page=3) gives Ψ(x,y) ≥ x^(1−log log x/log y) for x > 4 and 2 < y < x. Test all prime bases through y = max(5,(log N/(1+b))^(1/(1−b))) for N = X+2 and 0 < b < 1. Set x = min(q,N^(1/(1+b))). Then r ≤ x^b. If x ≤ y, base r rejects. Otherwise Ψ(x,y) ≥ x^b ≥ r, giving at least r distinct smooth residues modulo q satisfying a^(r−1) = 1, impossible. Use SmoothRange.excludes with the sharper smooth-count input. This changes the cutoff in ExactRange.fourth_power for b = 3/4 to max(5,(4 log N/7)^4) and requires the external smooth-count theorem.

## E20, E5 and E2

Following [Platt and Trudgian, Lemma 3](https://arxiv.org/pdf/1803.01925#page=5), let T count smaller endpoints and Bₙ = Brun.partialSum(n+2). Assume T(n) ≤ A n/log² n for every n ≥ x ≥ 3. The quantity Bₙ − 2T(n)/n + 2A/log(n−1) decreases by ΔB ≤ 2ΔT/(n+1) and log n − log(n−1) ≥ 1/n. It dominates Bₙ. BrunTail therefore gives B−Bₓ ≤ 2A/log(x−1)−2T(x)/x. Under E20 this gives limsup log x · (B−Bₓ) ≤ 4C₂·3.1858547324 ≈ 8.41271858, where C₂ is the twin-prime product. E20 supplies only an eventual bound, so this argument cannot use the E5 cutoff numerically without an effective onset.
