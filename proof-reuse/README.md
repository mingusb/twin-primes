# Prime Windows proof archive

These declarations came from the unified Lean 4.38.0-rc2 build of the twin-prime calculator. They were outside the dependencies of the 2,034 theorems cited in that edition of the paper. They may be useful for later results. The archive preserves 2,782 theorems and 788 definitions from 652 modules, including 178 private declarations. The original modules also contain the 730 diagnostic lines removed during pruning.

## Find a proof

Start with [index.tsv](index.tsv) or search from this directory using Python 3. No installation or internet access is needed.

```sh
python3 lookup.py "divisor" --limit 10
python3 lookup.py Calculator.Aggregate.original79 --full --deps
python3 lookup.py PrimeWindows.Gap.fifty_sizes --json
python3 verify.py
```

An exact name returns its declaration. A word search matches the name, module and source. The dependencies option follows links within this archive. The JSON option includes the complete text and original source location for each result.

## For future proof work

1. Search [index.tsv](index.tsv) for names or [catalog.jsonl](catalog.jsonl) for exact declaration text. Source ranges use one-based inclusive line numbers in the unified build before pruning.
2. Read the corresponding file under [context/Proofs](context/Proofs). Each file is a complete pre-pruning module with its imports, variable declarations, sections, notation, comments and proofs. Files end in .lean.txt to keep them out of Lean builds.
3. Inspect [references.jsonl](references.jsonl) for direct constant references in each declaration's type and value. Each pair lists a constant and its defining module. The archive records 5,559 direct links to other archived declarations. Generated helpers, private names and elaboration dependencies may require additional context.
4. Port the smallest useful result into the current module. Recheck it with Lean and compare its assumptions to the new goal. Copying a whole original module into a newer checkout could replace later work or introduce duplicate definitions.

## Provenance

[modules.jsonl](modules.jsonl) records upstream source paths, original module names, diagnostic line numbers and checksums for both versions. [metadata.json](metadata.json) records the source inventory, toolchain and counts. The snapshots correspond to the unified Lean port. Its module names and source locations can differ from the upstream revision. The [source inventory](../Lean/sources.tsv) lists each original file and its checksum alongside the path and checksum of the compiled version. Original work and third-party notices are preserved in [LICENSE](LICENSE) and [licenses](licenses).

The read-only verifier checks each archived snippet against its original file, follows the archived dependency index, and reconstructs all 652 pruned files in memory. Both versions must match their recorded SHA-256 hashes.
