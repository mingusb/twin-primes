# E8 · 3,509 sizes of prime gaps

Choose a positive integer *d*. Say that it qualifies if, however large a lower bound you set for the previous prime gap, you can find three consecutive primes *a*, *p*, *q* with *p − a* above that bound and *q − p = d*. Count *d* once.

[Certified.lean](Certified.lean) proves that at least **3,509** choices of *d* at most one million qualify. The declaration `PrimeWindows.Gap.explicit_million` gives the whole statement in terms of integers, primality, inequalities and finite sets. It takes no hypotheses. It does not identify a particular qualifying difference such as 2.

Theorem 2 of [Adnan Ahmad](https://hexagonmath.org/pdf/2612.03963v1) gives ⌊1,000,000 / 294⌋ = 3,401. We improve the selection threshold, use the three residue classes modulo 3, and bound double counting when we force a second position in one class. For every nonnegative *L*, if *N* = ⌊(*L* + 2)/6⌋ and *G* counts qualifying sizes through *L*, the proof gives

**2403 N ≤ 115345 (G + 1).**

At a million this first inequality gives 3,472. To get 37 more sizes, [put two copies of the same marks on a grid](../PairedShifts.lean). Each missing half-distance outside the zero class modulo three rules out at most one grid separation. For suitable shifts the copies retain the same omitted residues. The [lists of forced shifts](../PairedResidues.lean) by themselves raise the lower bound to 3,507. To test 3,509, count each distinct exclusion just once. Four additional shifts follow because the pairs listed in Theorem 7 give the same exclusions. With 39 known entries in each nonzero class, the [three inequalities](../PairBudget.lean) give the contradiction. At any cutoff the translated copies also give

**G(*L*) ≥ ⌊max(500*L* − 376000, 0) / 142529⌋.**

[SixGrid.lean](SixGrid.lean) checks a second conclusion from the 50-mark theorem. Pick a positive integer *a*. One of the 85 multiples 6*a*, 12*a*, …, 510*a* qualifies. The 50-mark difference property by itself cannot guarantee this among the first 84. This recovers the diameter bound of Ahmad's Theorem 3. The statement of sharpness makes no assertion that any particular prime gap is impossible.

The calculator also preserves the simpler bound ⌊*L* / 290⌋. The separate 34-mark calculation of 5,596 uses [Song and Yue's weighted estimate](https://hexagonmath.org/pdf/2612.03065v1). That input is absent from the 50-mark proof. The [multiples-of-210 example](../ResidueBarrier.lean) explains why applying the 50-mark difference property alone can never give more than 4,761 at this cutoff.

## Verify the result

From the repository root on Linux, with Git, elan, Python 3 and GNU tools, run

```sh
bash calculator/recurrence/replay.sh
```

The script fetches a pinned upstream checkout into the ignored `.fact-cache/recurrence` directory. It checks the digest of the Lean sources and build configuration, uses [the fixed dependency manifest](dependencies.json), and compiles the bounded-gap sieve and Bombieri–Vinogradov modules with Lean 4.33.1. Plan for several gigabytes of downloads and build products on the first run. The two upstream targets are cached. A matching checkout can also be supplied via `E8_LIBRARY`.

Each run starts with a new directory for this project's declarations. [stage.py](stage.py) copies the relevant declarations from the main build, with file and line annotations. It changes the import graph to avoid the other calculator projects. No previously compiled Lean 4.36 file is imported. The combined result and its dependencies must elaborate with one toolchain. The [citation check](RecurrenceCitations.lean) rejects any axiom outside propositional extensionality, classical choice and quotient soundness and compares the output to the [recorded report](../../paper/citations-e8.txt).

An optional additional replay uses Lean's kernel from an empty environment, including all imported declarations.

```sh
bash calculator/recurrence/replay.sh --fresh
```

This pass can take substantially longer. It uses the same kernel as Lean. It does not check the English exposition, the bibliographic comparisons or priority.

## How the proof fits together

1. [Sieve50.lean](Sieve50.lean) proves positivity for each eligible residue at each sufficiently large scale. [Progressions.lean](Progressions.lean) keeps that residue and extracts two prime hits. A bound on the distance between two primes by itself would lose the residue.
2. [AfterDyadic.lean](../AfterDyadic.lean) chooses residues that make the unmarked positions composite. It extracts two consecutive prime hits, with the required gap before the first, and then lets that gap grow.
3. [Weighted50.lean](../Weighted50.lean) and [TriadCount.lean](../TriadCount.lean) restrict the number of selected positions. [TriadBudget.lean](../TriadBudget.lean) handles the case in which the first residue class has at least two choices. With only one choice, [TriadMirror.lean](../TriadMirror.lean) injects the obstructing positions into repeated representations with at most one exception. [TriadSwap.lean](../TriadSwap.lean) checks the two forced positions. [TriadReject.lean](../TriadReject.lean) rules out that last case. [TriadResult.lean](../TriadResult.lean) gives the bound at all cutoffs.
4. [PairedShifts.lean](../PairedShifts.lean), [PairedResidues.lean](../PairedResidues.lean) and [PairBudget.lean](../PairBudget.lean) supply the translated-copy bound and its exact value at a million.
5. [Certified.lean](Certified.lean) applies the counting proof to actual primes and expands the final proposition. [BenchSignals.lean](../BenchSignals.lean) supplies the formula evaluated in the browser.

## Sources and attribution

The mathematical basis is the [Polymath8b sieve](https://arxiv.org/abs/1407.4897) and the reduction in [Ahmad, Proposition 5 and Lemma 6](https://hexagonmath.org/pdf/2612.03963v1). The deductions require the intermediate residue information in the sieve proof.

* [Axiom Math, PrimeGapsLib](https://github.com/AxiomMath/PrimeGapsLib/tree/1faa7b14e82ddebc2772dfb9153922f01b106477) supplies the sieve analysis and 50-tuple certificate. The opening of `fromBV` adapts their `Gaps246.thm_dhl`. The changed conclusion preserves the positivity statement of `Gaps246.enlarged_S_positive`. The adapted material retains the [Apache 2.0 license](LICENSE).
* [Jonas Whidden, Bombieri–Vinogradov](https://github.com/kimihiro64/bombieri-vinogradov/tree/7a1748306e026825ed6a5555516cc2f28989b2ac) supplies the proof of prime distribution used here.
* [BigO-Hunter, prime-gaps-246-lean](https://github.com/BigO-Hunter/prime-gaps-246-lean/tree/2e10d7a6ed009680c80210948fc513ddc6d13a15) joins the two libraries, including the shared prime-counting definitions. Its [attribution file](https://github.com/BigO-Hunter/prime-gaps-246-lean/blob/2e10d7a6ed009680c80210948fc513ddc6d13a15/NOTICE.md) records the additional upstream code. The full integration is fetched during replay.
