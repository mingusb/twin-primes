# Replay of the Carmichael counting theorem

The proof of Erdős problem 1057 is by [Kohlmeyer, Kruer, Howe and Huffman](https://github.com/JENW1N/erdos1057-lean/tree/fd7bc2cac0e0518406be9eb6f07b29cb5239b0e3). Our code applies that theorem to the number of composite survivors of the base-2 test. The implication in [CarmichaelGate.lean](../CarmichaelGate.lean) can be checked in the main project. The actual transfer uses the version of Lean in the external proof.

On 20 December 2026, the modular build from source and the independent Lean kernel replay succeeded on 320 upstream files. The two extra files checked the target and the application. The [receipt](../evidence/carmichael_modular.json) names the compiler commit, source manifest and output hashes. We compared all 644 compile and replay receipts against their logs and checked the project object files. The external proof was built in its own isolated environment at Lean 4.35.0-rc2. The main project uses Lean 4.36.0.

## Reproducing the application

Use the external revision and its [modular dependency specification](https://github.com/JENW1N/erdos1057-lean/blob/fd7bc2cac0e0518406be9eb6f07b29cb5239b0e3/BUILD.md). Put the 320 compiled modules and the matching dependencies on `LEAN_PATH`. In an empty directory with the main project path in `ROOT`, run the following from the matching toolchain.

```bash
set -euo pipefail
export LEAN_PATH="$PWD:$LEAN_PATH"
sed '1s/import FermatBank/import Mathlib/' "$ROOT/CarmichaelGate.lean" > CarmichaelGate.lean
sed '1s/import Challenge/import ActualErdos1057Target/' "$ROOT/erdos1057/ApplySource.lean" > ApplyModular.lean
lean --trust=0 -DElab.async=false -o CarmichaelGate.olean CarmichaelGate.lean
leanchecker CarmichaelGate
lean --trust=0 -DElab.async=false -o ApplyModular.olean ApplyModular.lean
leanchecker ApplyModular
```

The only source changes are the two first-line imports. The upstream build uses the answer convention `-Dweak.google.answer=always_true`. The application separately checks that the theorem states `True ↔ Source`, extracts `Source` using the proof of True and checks the explicit counting limit and obstruction. It rejects dependencies outside `propext`, `Classical.choice` and `Quot.sound`. No axiom asserting the counting limit is admitted. The count concerns all integers. It gives no lower bound on the number of false positives restricted to positions two above a prime.
