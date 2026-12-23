# Which older results change the rejection target?

We screened arXiv metadata by submission year through 2024. The 34 annual number-theory queries for 1991–2024 returned 43,574 entries. Eighteen topic queries across categories brought the total to 43,813 distinct records. The screen shortlisted 416 for relevance and examined 20 versioned papers. We matched all 3,380 IDs on the [2024 monthly announcement lists](https://arxiv.org/list/math.NT/2024-12?show=2000). The 3,383 papers filed during 2024 have slightly different date boundaries. Metadata and keywords can miss relevant papers, older versions and pre-arXiv work.

The following is a controlled comparison in the [calculator](../docs/index.html). We keep its **current** exclusion debit and vary only E20 and E21. The last two columns are recalculations. They are not claims by the cited authors.

| Sources for the ceiling and supply | E20 | E21 | Retained floor E22 | Strict rejection limit at 10× |
|---|---:|---:|---:|---:|
| [Lichtman, Theorem 1.1](https://arxiv.org/pdf/2309.08522v1#page=2) and [Li, Theorem 1.3, May 2024](https://arxiv.org/pdf/2405.05727v3#page=2) | 3.2290 | 1.238 | 0.302835681258 | −0.206559293889 |
| [Pascadi, Corollary 1.4](https://arxiv.org/pdf/2505.00653v2#page=3) and [Li, Theorem 1.3, May 2025](https://arxiv.org/pdf/2405.05727v4#page=2) | 3.203 | 1.2759 | 0.340735681258 | 0.197701554654 |
| [Paper E20 and E21](../PrimeWindows-Research.pdf) | 3.1858547324 | 1.2881656798 | 0.353001361058 | 0.337264406662 |

A negative limit leaves no room for a nonnegative rejection count. With the first row, moving to 11× gives approximately 0.095685776722 in units of H(y). The limits are rounded for comparison. Use exact fractions for strict tests. The larger constants in Theorem 1.1 of Li's papers count representations of an even integer, so they cannot simply replace E21.

There is a historical shortcut for one step. [Pomerance, equation (1), 1981](https://math.dartmouth.edu/~carlp/PDF/paper32.pdf) already gives a bound on all base-2 pseudoprimes small enough for the asymptotic false-pass comparison. Every composite passing both tests passes the base-2 test. The [explicit I15 estimate](../src/PartnerQuarter.lean) uses the restricted family. Neither estimate bounds the number of rejected partners.

[Reproduce the numerical comparison locally](mcp/README.md). The starting constants remain contingent on the source hypotheses and the required rejection estimate remains open.
