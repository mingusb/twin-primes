# The Lean proofs

A single import, `import Solution`, brings together the **2,034 distinct theorems** cited in [A Calculator for Twin-Prime Bounds](../PrimeWindows-Research.pdf). The [index](https://mingusb.github.io/twin-primes/proofs/) connects each theorem to its statement, the precise line of Lean, the page of the article and the page of the [source appendix](../PrimeWindows-Appendix.pdf).

For example, [the joint bound](https://mingusb.github.io/twin-primes/proofs/#Calculator.Measured.recovered) guarantees at least 65 pairs in the example. [Direct enumeration](https://mingusb.github.io/twin-primes/proofs/#Calculator.Measured.direct) gives 70. The [sufficient condition for infinitely many pairs](https://mingusb.github.io/twin-primes/proofs/#GapTwo.Shape.from_sum) requires an estimate on arbitrarily late intervals. The twin prime conjecture remains open.

## Check the export

The [compressed export](https://github.com/mingusb/twin-primes/releases/download/2026-12-23/PrimeWindows-proofs.ndjson.zst) contains the proof terms and their dependencies. It lets readers check the results without compiling the project. The export is 170 MiB compressed and 1.29 GiB decompressed. The checkers also require working memory and time.

Use Linux with Python 3.11 or later, zstd and the [Lean 4.38.0-rc2 distribution](https://github.com/leanprover/lean4/releases/tag/v4.38.0-rc2). Make sure `con-ron` and `leanchecker-paranoid` from that distribution are on your PATH. From this directory, with the downloaded file in the same directory, run

```sh
python3 verify.py --export PrimeWindows-proofs.ndjson.zst
```

The script verifies the uncompressed digest, all 2,034 named declarations and the axioms. It then runs `con-ron --verified` and `leanchecker-paranoid --from-export` separately. Use `--jobs N` to set the worker count for con-ron. The Lean kernel replay runs on one core.

For a faster inventory check, add `--inspect-only` to skip both proof checkers. Without a download, `python3 verify.py` checks the repository files, references, declaration locations and recorded axiom sets only. Neither inventory check verifies proof terms.

## Build from source

For a clean build, install Git and elan on Linux. The [toolchain](lean-toolchain) pins Lean 4.38.0-rc2, and the [manifest](lake-manifest.json) pins Mathlib and its dependencies. Put the toolchain’s bin directory on your PATH. Run `python3 verify.py --rebuild` from this directory. This fetches Mathlib’s cache, builds Solution, exports the cited theorems and runs both checkers. This takes considerably more resources than replaying the published export.

The [combined import](Proofs/Solution.lean) and 1,594 project files appear in the appendix. The build also includes 1,815 external modules and 124 generated data files. The [source inventory](sources.tsv) lists origins and digests. [Paper references](proofmap.json) preserve manuscript order, and the [theorem index](paper-index.tsv) maps declarations to source lines. [Statements](statements.jsonl) were printed from Lean using [this command](Verification/Types.lean.txt).

## Verification and scope

All 2,034 cited statements are theorems. Their 2,045 occurrences span 261 entries in the paper. The [axiom audit](Verification/all.checked) permits only propositional extensionality, classical choice and quotient soundness. The unified build uses classical choice in [17 proofs](../paper/axiom-changes.json) whose original builds did not use it. This difference predates pruning.

Pruning removed 3,570 declarations across 652 modules. The incremental build checked 2,744 modules, including their dependents. [The comparison](Verification/exact.json) covers 65,826 declarations in the local dependency closure. Of those, 65,819 matched exactly. The other seven differed only in automatically generated names of bound variables, as confirmed by [the second check](Verification/alpha.log). The full exports differ in [eight bytes](Verification/hygiene.json) in those generated names. The [before](Verification/before-dce.checked) and [after](Verification/all.checked) theorem audits match byte for byte. The [reuse archive](../proof-reuse/) preserves removed declarations outside the build and appendix.

The [con-ron record](Verification/all.conron.log) and [Lean kernel record](Verification/all.lean.log) concern the same [uncompressed export](Verification/all.sha256). These checks establish the formal statements under their stated hypotheses. Readers still need to match those statements to the mathematics in the paper and check the interpretation of any external data.

The [MIT license](LICENSE) covers the original Lean code. The [third-party notices](licenses/) preserve the terms for external work.
