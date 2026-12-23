# Which recent papers would change the calculator?

Search completed 22 December 2026 UTC. The aim was to find an estimate that could replace a hypothesis or improve a proved bound. For each candidate I checked what was counted, which shifts were allowed and whether the estimate held in the required residue class.

The [50 sources](sources-2026-12-22.tsv) contributed [4,135 metadata records](records-2026-12-22.tsv). I screened titles and followed up on selected papers. This is a curated search. The counts include unrelated work, records that may describe the same work on different services, and preprints.

| Source | Records | Scope |
| --- | ---: | --- |
| 48 journals via [Crossref](https://api.crossref.org/works) | 1,219 | Searches by ISSN for new entries or online publication from 1 November, plus December publication dates through 22 December. Queries vary by venue. Counted once per DOI. |
| [arXiv math.NT](https://arxiv.org/list/math.NT/2026-12?show=2000) | 2,323 | October, November and December listings, including recent entries and replacements. Counted once per identifier. |
| [Hexagon](https://hexagonmath.org/search?q=twin+primes) | 593 | Twin primes, prime gaps and MSC codes 11N05, 11N36, 11N32, 11N35, 11N13, 11N25 and 11P32. Versions collapsed. |

Journal links in the source list show example lookups. The record list fixes the actual set screened. Search indexes change and late deposits can escape a date filter.

## What made a difference

- **E8 and E9.** [Adnan Ahmad, Theorems 2 and 3](https://hexagonmath.org/pdf/2612.03963v1) gives a comparison of 3,401 different sizes through a million, and an optimal diameter of 510 for an admissible set of 50 multiples of six. Each counted size must occur between consecutive primes immediately after arbitrarily long prime gaps. Our [counting proof](../../calculator/PairBudget.lean) uses two translated sets and counts coincident exclusions only once to obtain 3,509. The [standalone proof](../../calculator/recurrence/Certified.lean) supplies the distribution of primes. [SixGrid](../../calculator/recurrence/SixGrid.lean) checks the guarantee through 510 times any positive multiplier and its sharpness under the 50-mark difference rule.
- **The stronger calculation.** [Song and Yue, Lemma 3.1115](https://hexagonmath.org/pdf/2612.03065v1) supplies the 34-shift input for 5,596. The [single-interval test](../../calculator/WindowSurplus.lean) specifies a sufficient inequality for each translated pattern. Lean checks the reduction. A uniform way to produce the required intervals is still missing from the standalone proof.

## Why these other papers did not change the count

- [Hamed Ebadi, Theorem A and Hypothesis 7.11](https://arxiv.org/pdf/2612.25640#page=47) isolates a signed remainder for the specific shift two. Its contribution can still cancel the lower bound. The hypothesis controlling that remainder is open in the manuscript.
- [Joshua Kovacich](https://hexagonmath.org/pdf/2612.05749v1) gives abstract sieve sequences with no mass on primes despite cancellation tests at subpower levels. A method using those tests alone must also explain why these sequences are excluded. Its conclusion concerns that class of sequences.
- [Ke Yu](https://hexagonmath.org/pdf/2612.05746v1) improves an asymptotic estimate for admissible tuple diameters. The calculator would need a specific improvement at its small fixed number of marks.
- [Brice Pouly](https://hexagonmath.org/pdf/2612.05418v1) gives a criterion for Elliott–Halberstam. Applying the criterion requires proving the zero estimates in it.

This search does not establish priority for any numerical comparison. The [theorem index](../PROOFS.md) and [19-target audit](../CLAIMS.md) identify the actual premises used by the calculation.
