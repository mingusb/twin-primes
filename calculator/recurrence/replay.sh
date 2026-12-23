#!/usr/bin/env bash
# Check E8 independently of the main calculator, starting at the project root.
# Set E8_LIBRARY to reuse an existing checkout of the exact pinned sources.
set -euo pipefail
here=$(cd -- "$(dirname -- "$0")" && pwd)
repo=$(cd "$here/../.." && pwd)
cache="$repo/.fact-cache/recurrence"
upstream=2e10d7a6ed009680c80210948fc513ddc6d13a15
digest=1337d0ec86b81737575e8d6dd3b08c30d1ce145c0cb308b3a90b0e15a65558a9
lib=${E8_LIBRARY:-"$cache/$upstream"}
mkdir -p "$cache"
if [[ ! -e "$lib" && -z "${E8_LIBRARY:-}" ]]; then
  git init -q "$lib"
  git -C "$lib" fetch -q --depth=1 https://github.com/BigO-Hunter/prime-gaps-246-lean "$upstream"
  git -C "$lib" checkout -q --detach FETCH_HEAD
fi
cd "$lib"
actual=$(find Submission Submission.lean lakefile.toml lean-toolchain -type f \
  \( -name '*.lean' -o -name lakefile.toml -o -name lean-toolchain \) |
  LC_ALL=C sort | xargs -d '\n' sha256sum | sha256sum | cut -d' ' -f1)
if [[ $actual != "$digest" ]]; then
  echo "Unexpected files in $lib. Expected the sources at $upstream." >&2
  exit 1
fi
if [[ ! -f lake-manifest.json ]]; then cp "$here/dependencies.json" lake-manifest.json; fi
cmp "$here/dependencies.json" lake-manifest.json
unset LEAN_PATH LEAN_SRC_PATH
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-3}
export ELAN_TOOLCHAIN="$(cat lean-toolchain)"
lean --version | grep 'version 4.33.1,'
if [[ ! -s .lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean ]]; then
  lake exe cache get
fi
lake build +Submission.PrimeGaps.Bounded246:olean +Submission.Solution:olean
out=$(mktemp -d "$cache/verify.XXXXXXXX")
trap 'rm -rf -- "$out"' EXIT
python3 -B "$here/stage.py" "$out"
cp "$here"/*.lean "$out"
export LEAN_PATH
LEAN_PATH="$out:$(lake env python3 -c 'import os;print(os.pathsep.join(os.path.abspath(p) for p in os.environ["LEAN_PATH"].split(os.pathsep) if p))')"
cd "$out"
for f in WindowBase WindowTable WindowCount WindowRefined PairedShifts PairedResidues PairBudget Progressions Sieve50 Certified SixGrid RecurrenceCitations; do
  echo "Checking $f"
  lean -j2 -DwarningAsError=true -o "$f.olean" "$f.lean" 2>&1 | tee "$f.log"
  if grep -Eq 'sorryAx|declaration uses .sorry.|Lean\.ofReduceBool' "$f.log"; then exit 1; fi
done
grep '^cited|' RecurrenceCitations.log | cmp - "$repo/paper/citations-e8.txt"
if [[ "${1:-}" == --fresh ]]; then leanchecker --fresh -v Certified; fi
echo "E8 passed. The explicit theorem counts at least 3,509 distinct sizes."
