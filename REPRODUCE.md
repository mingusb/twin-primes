# Reproduction guide

Start at the repository root in a Linux shell. The [article](PrimeWindows-Research.pdf), [appendix](PrimeWindows-Appendix.pdf) and [audit of 19 comparisons](paper/status.pdf) are ready to read. The [guide](PROJECT_GUIDE.md) explains which conclusions depend on additional inputs. No cloud account is needed.

## 1. Use or check the calculator

Open `calculator/TwinPrimes.html` in your browser, or serve `docs/` locally with `python3 -m http.server 8080 --bind 127.0.0.1 --directory docs` and visit <http://127.0.0.1:8080/>. The static site has no server-side code. [Local agent tools](calculator/mcp/README.md) are optional and separate.

For quick checks use Python 3.11 or newer and Node 22 or newer. The checks below use the archived Lean exports. They do not recompile Lean.

```sh
set -e
(cd src && sha256sum --check --quiet sources.sha256)
python3 -B calculator/module_plan.py check
python3 -B calculator/verify_extension.py
python3 -B paper/citations.py
python3 -B calculator/build.py --check
python3 -B calculator/offline.py --check
for test in check enumerate coverage targets requirements
do
    node "calculator/$test.cjs"
done
```

For the browser tests install Playwright with Chromium, including any system libraries it requests. Node 24 was used for the release checks. Run from the root.

```sh
npm install --no-save --package-lock=false playwright
npx playwright install chromium
for test in browser paths worksheet research
do
    node "calculator/$test.cjs"
done
node calculator/browser.cjs --offline
npm ci --prefix calculator/mcp --ignore-scripts
npm test --prefix calculator/mcp
```

For separate comparisons against an arithmetic solver, install `z3-solver` in a Python environment and run the following. These comparisons test implementations on specified domains. They cannot verify a conjectural input about primes.

```sh
for test in independent strategy_check chain_check joint_check surface_check
do
    python3 -B "calculator/$test.py"
done
```

### Exact weighted sums

The one-page inequality is `GapTwo.Shape.displayed` in [ShapeEquation.lean](research/gap-two/ShapeEquation.lean). Theorems `net_eq`, `below` and `from_sum` relate the displayed sum to the hit count, bound the sum and state the remaining hypothesis. Theorems `four_percent` and `six_per_million` check the two fixed examples. The calculator tests recompute the seven coefficients using the polynomial definition, check both sides of the thresholds and distinguish exact equality in the fixed test from the strict moving test.

Run `node calculator/moments.cjs` for the algebra and observation checks, including the three-sum example and the comparison with the asymptotic threshold. These tests use constructed inputs. The two-bound example uses a deficit of 0.03 M/L and a drop of at most 0.04 M on the same intervals. It checks a saving of 3/160 in units of M/L against `PairedSelect.lean`. The inputs are hypothetical. `ProfileCutoff.lean` covers the original single-score cutoff. The theorem on consecutive factor counts is checked in `ChenFactorial.lean` by the replay below. Run `python3 -B research/gap-two/replay.py --check-order` to verify the dependency list without invoking Lean. To check the full proof against the analytic library use `WITH_MOMENTS=1 bash calculator/close/replay.sh` as described in [the proof guide](research/gap-two/README.md). Rebuild the [one-page note](research/gap-two/Scoring.pdf) with `pdflatex -halt-on-error -output-directory=.fact-cache/manuscript research/gap-two/Scoring.tex` after creating the output directory.

## 2. Check the new counts above 10¹⁹

The two counts are observations. The [first program](calculator/extension.py) divides the range into 20 disjoint blocks for purposes of counting. The [second](calculator/recount.py) uses a different implementation and divides each block into 16 parts. The endpoints are 4 modulo 6. No twin pair in this range can straddle one of those cuts. [The stored counts](calculator/extension.csv) and [320 subcounts](calculator/recount.txt) are compared to the inputs and integer sums in [RightObserved](calculator/RightObserved.lean) by `verify_extension.py`.

A full recount is CPU intensive. Build [primesieve 13.0](https://github.com/kimwalisch/primesieve/tree/bb989ac1608741cb7ac9ad41c95c3fc6ec8e3f53) on a 64-bit machine and save [TwinPrime.cpp](https://github.com/ktprime/ktprime/blob/b6a08390755913f3d4b6ee7110510f08a9cb78bc/TwinPrime.cpp) at the pinned revision. The second wrapper verifies the source digest and compiles the counting code with g++. Substitute the two local paths below.

```sh
python3 -B calculator/extension.py --primesieve /path/to/primesieve --threads 4 --check calculator/extension.csv
python3 -B calculator/recount.py /path/to/TwinPrime.cpp --jobs 4 --check calculator/extension.csv 2> recount-local.txt
cmp recount-local.txt calculator/recount.txt
```

## 3. Recheck the Lean proofs

### One build for the paper

The [unified Lean project](Lean/) includes all 2,034 theorems cited by the superscript Lean links. Start with its [verification instructions](Lean/README.md#check-the-export) to replay the checked export or compile from source. The [searchable index](https://mingusb.github.io/twin-primes/proofs/) and [listings](PrimeWindows-Appendix.pdf) use this build. Run `python3 -B paper/citations.py` to compare the manuscript’s references with both the unified and original indexes.

The original builds below reproduce the separate calculations and historical source links, including the numerical comparison tables. Their older toolchains are unnecessary for the unified project.

### Standalone count of 3,509 recurring gap sizes (E8) and the 510a bound (E9)

Install elan, Python 3, Git and the usual GNU command-line tools on Linux. This build runs independently of the calculator and the large data tables.

```sh
bash calculator/recurrence/replay.sh
```

The [replay guide](calculator/recurrence/README.md) describes the external sources, the result and the optional fresh kernel replay. The first build downloads Lean 4.33.1 and Mathlib and builds the two named prime-gap targets. Pass `--fresh` for an additional kernel pass starting with an empty environment. It can take substantially longer. The [expanded conclusion](calculator/recurrence/Certified.lean) makes no assumptions about the distribution of primes. The [second statement](calculator/recurrence/SixGrid.lean) handles multiples of six. No part of this check depends on the 34-shift estimate used for 5,596 or 324a. The optional fresh pass checks the expanded count in the Certified module.

### Main project and calculator

Install elan with the version in [src/lean-toolchain](src/lean-toolchain). The [main project](src/lakefile.toml) pins Mathlib. The [source manifest](src/sources.sha256) covers the original modules. The calculator has a separate [dependency plan](calculator/module_plan.py).

```sh
cd src
lake update
lake exe cache get
lake env bash check.sh
lake env bash ../calculator/replay.sh core
cd ..
```

`core` excludes modules depending on the large Brun data packets. For the full replay, follow [the Brun instructions](src/brun/README.md) through the generation and checking of the data packets and the upper bound. Keep the resulting `src/build/packets` directory. The new count above 10¹⁹ is a separate input. Then, from the root, run

```sh
(cd src && lake env bash ../calculator/replay.sh all)
bash calculator/close/replay.sh
python3 -B paper/citations.py
```

The first script checks the calculator proofs, exports, statement and axiom reports and several generated certificates. The [second build](calculator/close/README.md) uses Lean 4.33.0-rc1 with the upstream analytic library at its own pin. Its declarations appear in [the same proof index](paper/PROOFS.md). The [Carmichael-number application](src/erdos1057/README.md) uses a separate external proof.

The archived additional replay of the original modules used [Lean4Lean](https://github.com/digama0/lean4lean/tree/d0d21c1f65677ea6b6cbf302e3c5f4b5d55c1436) and leanchecker. To repeat that check, install Lean4Lean for the pinned toolchain, set `LEAN4LEAN` to its executable and run `lake env python3 -B verify_proofs.py --new-snapshot --jobs 2 --output verified.log` in `src/`. See [the replay manifest](src/evidence/replay.json). This additional check does not cover every later module in `calculator/`.

## 4. Rebuild and update

After changing Lean expressions, use `python3 -B calculator/build.py --lean` with the above build available. For display-only changes use `python3 -B calculator/build.py`. Run `python3 -B calculator/offline.py` to refresh the standalone page. Review regenerated artifacts and rerun section 1. [The worksheet guide](calculator/README.md) describes the dependency map. The website does not rerun Lean on visitors' computers.

The article uses pdfLaTeX, with [main.tex](paper/main.tex) and [TwinMacros.tex](paper/TwinMacros.tex) together. The [status sheet](paper/status.tex) is separate. Use a TeX Live installation with the standard mathematics packages. From the root run

```sh
mkdir -p .fact-cache/manuscript
(cd paper && for i in 1 2 3
do
    pdflatex -no-shell-escape -halt-on-error -output-directory=../.fact-cache/manuscript main.tex
done)
(cd paper && pdflatex -no-shell-escape -halt-on-error -output-directory=../.fact-cache/manuscript status.tex)
```

Review the resulting PDFs before replacing the distributed copies. To check local links, check the appendix against the retained project files, and test an isolated two-file article build, run `python3 -B paper/check_release.py --article-zip .fact-cache/Twin-Primes-arXiv.zip` with PyMuPDF installed. The last step compares the article and score note page by page to their distributed PDFs and checks that the score note fits on one US Letter page. It does not contact a preprint server. To typeset the [Lean appendix](paper/appendix.py), install PyMuPDF, LuaLaTeX, minted, Pygments and their dependencies. Run `python3 -B paper/appendix.py --jobs 2`. This uses shell escape for syntax highlighting, so run it only on trusted sources. The appendix lists the retained project files, including the combined import. Separate data packets, dependency checkouts and archived code are excluded. Run `python3 -B paper/proof_index.py --write` after rebuilding the appendix to refresh the web index.
