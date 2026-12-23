# A calculator for twin-prime bounds

**Brian Mingus · Cognatory, LLC**  
[Paper](PrimeWindows-Research.pdf) · [Proof status](paper/status.pdf) · [Theorems by section](paper/PROOFS.md) · [Lean listings](PrimeWindows-Appendix.pdf) · [Reproduce the calculations](REPRODUCE.md) · [50-source literature check](paper/literature/README.md)

For each prime between 4,096 and 8,192, look two integers to its right. How many of those neighbors have to be prime, given only the counts reported by two sieves? Either sieve alone allows zero. Together they guarantee 65. Counting directly gives 70.

The question for a much later interval is what information would still let us rule out zero. The calculator gives a minimum for the specified count model and an example that attains it. A zero in that model means the supplied estimates leave open the possibility of zero. It says nothing about whether the interval actually contains twins.

## When does zero guarantee a twin pair?

The [one-page rule](research/gap-two/Scoring.pdf) gives a point to each surviving neighbor with one or four prime factors and charges every survivor a small deduction. For all sufficiently large X, even a net score of zero would force a twin pair. [Lean checks the full sum](research/gap-two/ShapeEquation.lean). Whether it reaches zero for arbitrarily large X is open.

Choose **Moving cutoff** in the [calculator](calculator/TwinPrimes.html#momentQuartic) to reproduce the one-page sum. **Four percent** and **Six hits** reproduce the fixed cutoffs in Section 4.28. The new sufficient rates, rounded up, are 3.71943% and 5.52836 hits per million respectively. Neither rate has been proved to hold arbitrarily far out.

## How many weighted sums determine the twin count?

In a separate calculation I use all the primes in the interval. A neighbor with k prime factors, counting repeats, contributes t to the power k − 1. At X = 10¹² the first seven readings on the paper's grid with absolute error at most 0.05 determine the count. Six can fit one table with a twin and another with none. The minimum is for nonnegative integer tables up to the specified ceiling. A table need not occur among primes.

Two readings give a different test for intervals sufficiently far out. The [bound for consecutive factor counts](research/gap-two/ChenFactorial.lean) guarantees that some of the points we deduct for composite partners can be put back. [The two-sum test](research/gap-two/ChenRule.lean) now uses overlapping lower bounds. At the original sampling rate we can add 0.017777857371 times the predicted count divided by log log X. [Keeping the difference](research/gap-two/PairedCrossover.lean) between those same readings adds further credit if it is below 7.75% of the predicted count. The first correction has a [sharp cutoff for the single score](research/gap-two/ProfileCutoff.lean) under the stated table constraints. [The composite-only test](research/gap-two/CompositeRule.lean) uses only the difference between the two readings. Its trial bounds use units of the predicted count divided by log log X. See the [article](PrimeWindows-Research.pdf) for both formulas. [The joint test](research/gap-two/MultiExact.lean) characterizes what a set of upper bounds on these drops can force in the adjacent-count model. The result includes a continuum of scales in a fixed compact subinterval of the positive reals. Proving either corrected score nonnegative on arbitrarily late intervals remains open.

Open [the calculator](calculator/TwinPrimes.html#moments) to choose the error, compare the two example tables and enter observations. [The proofs](research/gap-two/README.md) separate what is known about the actual primes from what follows from measurements alone.

## Try it

Download [TwinPrimes.html](calculator/TwinPrimes.html) and open the file in a modern browser. No installation or network access is required for the calculations. A local checkout can also serve the [static site](docs/index.html). See the [worksheet guide](calculator/README.md).

* Change one bound and inspect the rows that respond. A lock holds a value fixed while you vary the others. An unchanged row may measure a different population or have no proved transfer from your input.
* Compare the paper's two estimates for E20–E23. The buttons apply their inputs to the same worksheet. Both scenarios still require estimates about primes. The underlying [first](calculator/SingleConclusion.lean) and [second](calculator/CancelResult.lean) deductions spell out what they need.
* Open **Inspect all 23 tests** for the [scope of the tests](calculator/surface.md). The exhaustive check covers a specified family of inequalities. It does not enumerate all possible proofs of the twin prime conjecture.

## What has been proved?

The [19-row audit](paper/CLAIMS.md) revisits the comparisons that prompted this study. It covers a subset of the worksheet's 49 rows. E7, E26 and E27 have proofs without additional mathematical or data inputs in their stated ranges. E7 finds an admissible subset of 34 shifts among any 181 distinct integers. E26 and E27 bound how many composites pass a Fermat test, for very large cutoffs. For the other sixteen targets the audit separates the proved parts from the inputs still needed.

**E8 has a new unconditional result.** There are at least **3,509** distinct sizes of gaps between consecutive primes through one million that occur immediately after arbitrarily long prime gaps. Ahmad’s Theorem 2 gives 3,401. The gain of 108 uses two translated copies of a set of marks and counts each forbidden separation once. The [fully expanded statement](calculator/recurrence/Certified.lean) and its [standalone check](calculator/recurrence/README.md) include the prime-distribution argument. At 34 marks the calculator also shows **5,596**. That step still needs the weighted prime estimate of Song and Yue. The [counterexample](calculator/ResidueBarrier.lean) explains why the 50-mark difference test by itself can never give 5,596.

**E9 specifies a divisor.** Pick any positive integer *a*. Some multiple of 6*a* through 510*a* occurs immediately after arbitrarily long gaps. This matches Ahmad's Theorem 3. The [Lean proof](calculator/recurrence/SixGrid.lean) also checks that the 50-mark difference rule cannot guarantee a smaller multiplier. The calculator gives the separate 34-mark result through 324*a* with the cited input.

The [two counting programs](calculator/extension.csv) supply observations for E1. The [cross-check](calculator/verify_extension.py) ties their results to the integers used in the proof. Agreement cannot certify the observations. The [article](PrimeWindows-Research.pdf) gives the assumptions for the other comparisons and the next steps. No claim of infinitely many twin primes or of priority on all the comparisons is made here.

## Inside the repository

| Directory | Contents |
|---|---|
| [Lean](Lean/) | Unified build for the [2,034 cited theorems](https://mingusb.github.io/twin-primes/proofs/), verified export and source appendix. |
| [src](src/) | Original Lean modules, evidence, sieve experiments and pinned build. Earlier experiments retain their original inputs. |
| [calculator](calculator/) | Later Lean deductions, exports, browser tests, numerical checks and optional [local agent tools](calculator/mcp/). |
| [proof-reuse](proof-reuse/README.md) | Search 3,570 archived Lean declarations with [lookup.py](proof-reuse/lookup.py). Use `--deps --json` for original source and dependencies. The snapshots stay outside the build. |
| [research/gap-two](research/gap-two/) | Weighted sums, screened counts, the one-page equation and its Lean proofs. |
| [docs](docs/) | Static website. All arithmetic runs in the browser. |
| [paper](paper/) | Article sources, status table, statements, citation map and appendix builder. |

[PaperLib](https://github.com/google-deepmind/formal-papers) supplies the twin-prime specification under its [upstream license](LICENSE-PaperLib). The proofs also use [Mathlib](https://github.com/leanprover-community/mathlib4) and the dependencies identified in the paper. OpenAI Codex assisted with research, software, proofs, writing and review. This is a working research preprint.
