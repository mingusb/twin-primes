# Replaying the Brun calculation

The paper uses three inputs. They are assumptions about empirical data, separate from the proofs of the bounds.

1. A starting enclosure at 10¹⁷, from [Sorenson and Webster, section 4.1](https://arxiv.org/abs/1807.08777).
2. Corrected block counts by the larger prime from [Benjamin Chaffin](https://benchaffin.com/prime-races/prime-races.html), as archived by [Adam Henriksson](https://doi.org/10.5281/zenodo.24686577). The block table is external.
3. Cumulative sums of both members of every pair, [OEIS A118552](https://oeis.org/A118552). We also cross-check counts against [A007508](https://oeis.org/A007508).

## Exact integer check

From the repository root on Linux, run the following with Python 3.11 or later. The calculation has no package dependencies. The fetcher checks the original ZIP and the XZ member by SHA-256. If the data host is unavailable use `--zip /path/to/Brun_Constant_v1_Lean.zip` with the original Zenodo download.

```sh
cd src
mkdir -p build
python3 -B brun/fetch.py build/blocks.xz
python3 -B brun/reconstruct.py build/blocks.xz >build/reconstruction.json
cmp brun/expected.json build/reconstruction.json
```

The lower numerator is 1841801697048966723398140312167 with denominator 10³⁰. The upper numerator 1841801728583884083884851725930 applies only to the finite sum through 10¹⁹. The difference from the [Wright endpoint](https://github.com/teorth/optimizationproblems/pull/988) is at least 321062292067807212167 units of 10⁻³⁰. Our bound applies to the reciprocal sum. It does not imply that the set of pairs is infinite.

## Lean

Use the project toolchain and run `lake env bash check.sh` first. The streaming check reads the original table again.

```bash
set -eo pipefail
export LEAN_PATH="$PWD${LEAN_PATH:+:$LEAN_PATH}"
xz -dc build/blocks.xz | lake env lean -j2 --run brun/Check.lean
python3 -B brun/make_certificate.py build/blocks.xz build/packets
lake env python3 -B brun/check_certificate.py build/packets build -j 2
lake env python3 -B brun/check_certificate.py build/packets finish
```

The generated leaves store the counts as 32-bit digits. Each has a `decide +kernel` proof of the two charges. A join is valid only when the ending endpoint of its left child equals the starting endpoint of its right child. The final step checks the actual table against [the mathematical theorem](../BrunSources.lean). This can take hours. To resume a paused stage add `--resume`. For a clean audit omit it. The two optional independent replays of the generated declarations use the same commands with stages `leanchecker` and `lean4lean` after `build`. These require the corresponding executables.

The case for each local line is proved in [WheelLines](../WheelLines.lean) and [WheelGrid](../WheelGrid.lean). [BrunGrid](../BrunGrid.lean) verifies the fast lookup table. [BrunRetain](../BrunRetain.lean) proves monotonicity under the addition of valid lines. Rounding, charge summation and deduction of the final bound are separate from the selection of the integer tilts.

All counts are external premises even after the full packet check. The archive, the correct empirical interpretation of a source, and the truth of a measured input are outside the Lean kernel.

## The upper bound on the entire sum

We retain the smooth split in [Gu, equation (6)](https://github.com/FireflySentinel/optimization-constants-llm-experiment/blob/e0d28fe12260aabd03ae5b9250213e120a7ddb4f/brun-constant/PROOF_upper.md) and the analytic estimate in [Tiruviluamala, version 2](https://github.com/theslyprofessor/opt-certs-2026-12/tree/059163751e408b5b9ebebb0ce750ddda023480d0/C_81a_v2). The latter uses [the December 11 preprint, Theorem 1.1 and Corollary 1.2](https://github.com/openai/math/tree/0a7d702/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026). The estimates are recent and unrefereed.

The verifier gives 0.2294688980 and 0.0049837787 as upward-rounded contributions for the infinite part, for a total of 0.2344526767. We make this external result explicit in [TailInput](../RampTail.lean). It already includes some of the sum below 10¹⁹. The overlap is at least 0.000242481722673313550324993686. Subtracting the overlap reduces the finite upper estimate from 1.84158884967281558953693 to 1.841559246861210770334526732244. The two parts sum to at most 2.076011923561210770334526732244, below **2.076012**.

Run the following after `finish` from `src/`. The script reads the preceding Lean files and generates a proof for the overlap. The Lean compiler checks that calculation against the original blocks. It then checks the final inequality and the identifiers of the formal premises.

```bash
set -euo pipefail
python3 -B brun/ramp.py build/packets > build/ramp.json
cmp brun/expected-ramp.json build/ramp.json
cp brun/UpperResult.lean build/packets/
export LEAN_PATH="$PWD/build/packets:$PWD${LEAN_PATH:+:$LEAN_PATH}"
lake env lean -R build/packets -j2 -DElab.async=false -DwarningAsError=true -o build/packets/TableCredit.olean build/packets/TableCredit.lean
lake env lean -R build/packets -j2 -DElab.async=false -DwarningAsError=true -o build/packets/UpperResult.olean build/packets/UpperResult.lean
```

The data modules are named `TableCredit` and `UpperResult`. The first-stage theorems are [lower19](BrunResult.lean) and [upper19](UpperResult.lean).

### Matching the verified calculation

After generating both tables, use `python3 -B brun/receipt.py build/packets build/blocks.xz` to check source identity against the [dated replay summary](../evidence/brun_replay.json). Both checkers passed all 124 data modules on 20 December 2026. Lean4Lean reported 27,198 declarations for those modules. The summary also covers the two final applications and the credit for the overlap.

To replay the final three modules from `src/`, use the same exported `LEAN_PATH` as before, then run

```bash
for module in BrunResult TableCredit UpperResult
do
  lake env leanchecker "$module"
  lake env "$LEAN4LEAN" "$module"
done
```

The comparison in `python3 -B brun/ablate.py build/packets` keeps exactly the same prices in both decades and recomputes the two charges from scratch, using no centre displacement, each of the five centre bounds individually, and all five together.

### Finer overlap and unchanged tail

The refinement keeps the original prefix, moments, block counts, prices and analytic tail estimate. It prices shorter pieces of each packet with a more accurate bound on the logarithm. The [audit](../evidence/brun_refined.json) covers eight additional files and 381 declarations. The total `Table19.fineFull1` uses no axioms. [FineResult](FineResult.lean) passes the credit to the upper bound, with the original data and tail as explicit inputs.

After generating the original packets, use the same Lean paths and tools as above.

```bash
set -euo pipefail
python3 -B brun/refine.py build/packets build/packets > build/refined.json
cmp brun/expected-fine.json build/refined.json
cp brun/Fine{Kernel,Log,Cover,Result}.lean build/packets/
python3 -B brun/receipt.py build/packets build/blocks.xz
for module in FineKernel FineLog FineCover FinePart0 FinePart1 FinePart2 FineTotal FineResult
do
  lake env lean -R build/packets -j2 -DElab.async=false -DwarningAsError=true -o "build/packets/$module.olean" "build/packets/$module.lean"
  lake env leanchecker "$module"
  lake env "$LEAN4LEAN" "$module"
done
```

The optional `python3 -B brun/reprice.py path/to/verify_c81a_v2.py` checks a second seven-parameter input using [Tiruviluamala's unmodified checker](https://github.com/theslyprofessor/opt-certs-2026-12/tree/059163751e408b5b9ebebb0ce750ddda023480d0/C_81a_v2). It requires the precise source hash in the script. The resulting tail is a separate premise of `smaller_tail`. It is unused by `refined_upper`.
