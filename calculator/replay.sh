#!/usr/bin/env bash
# cd src && lake env bash ../calculator/replay.sh [check|export|audit|core|all]
set -euo pipefail
# Lake may hand us path entries relative to src. Resolve them before changing directory.
if [[ -n ${LEAN_PATH:-} ]]; then
  LEAN_PATH="$(python3 -c 'import os;print(os.pathsep.join(os.path.abspath(p) for p in os.environ["LEAN_PATH"].split(os.pathsep) if p))')"
  export LEAN_PATH
fi
cd "$(dirname "$0")/.."
mode=${1:-all}
if [[ $# -gt 1 ]]; then echo 'One mode expected' >&2; exit 2; fi
python3 -B calculator/module_plan.py check
if [[ $mode == check ]]; then exit; fi
out=$(mktemp -d)
trap 'rm -rf -- "$out"' EXIT
python3 -B calculator/module_plan.py "$mode" >"$out/plan"
if [[ $mode == all || $mode == audit ]]; then
  python3 -B calculator/verify_extension.py
  python3 -B calculator/single_grid.py | cmp - calculator/SingleTicks.lean
  python3 -B calculator/cancel_cells.py | cmp - calculator/CancelCells.lean
  python3 -B calculator/group_price.py "$out/group" >/dev/null
  for f in calculator/Group[0-9]*.lean; do cmp "$f" "$out/group/${f##*/}"; done
fi
(cd src && sha256sum --quiet --check sources.sha256)
packets="$PWD/src/build/packets"
if [[ ! -f src/BrunWidth.olean ]]; then
  echo 'Run lake env bash check.sh in src first.' >&2
  exit 1
fi
if ! lean --version | grep -q 'version 4.36.0,'; then
  echo 'Use Lean 4.36.0 from src/lean-toolchain.' >&2
  exit 1
fi
if grep -q $'\tpackets$' "$out/plan"; then
  if [[ ! -f "$packets/Table19.olean" ]]; then
    echo 'The full Brun proof needs Table19. Follow src/brun/README.md first.' >&2
    exit 1
  fi
fi
export LEAN_PATH="$out:$PWD/src:$packets${LEAN_PATH:+:$LEAN_PATH}"
mkdir -p "$out/Strip"
while IFS=$'\t' read -r name source; do
  base=calculator
  if [[ $name == PaperCitations436 ]]; then base=paper; fi
  if [[ $name == Strip.* ]]; then base=calculator/close; fi
  if [[ $source == packets ]]; then
    if [[ -f "$packets/$name.olean" && -f "$packets/$name.lean" ]] &&
        cmp -s "$packets/$name.lean" "src/brun/$name.lean"; then
      echo "Using Brun certificate $name"
      continue
    fi
    base=src/brun
    source="src/brun/$name.lean"
  fi
  echo "Checking $name"
  dest="$out/${name//./\/}.olean"
  options=(-j2)
  # Serialize the two large kernel reductions to avoid holding both in memory.
  if [[ $name == ChenGrid ]]; then options=(-j1 -DElab.async=false); fi
  if ! lean "${options[@]}" -R "$base" -DwarningAsError=true -o "$dest" "$source" >"$out/$name.log" 2>&1; then
    cat "$out/$name.log" >&2
    exit 1
  fi
  if grep -Eq 'sorryAx|declaration uses .sorry.|Lean\.ofReduceBool' "$out/$name.log"; then
    cat "$out/$name.log" >&2
    exit 1
  fi
done <"$out/plan"
python3 -B - "$out" "$mode" <<'PY'
import json
from pathlib import Path
import sys
root, mode = Path(sys.argv[1]), sys.argv[2]
exports = {}
for name, file in [('Export', 'formulas.json'), ('LiveExport', 'live.json'), ('WeightDigitsExport', 'digits.json')]:
    log = root / (name + '.log')
    if not log.exists():
        continue
    rows = [json.loads(s) for s in log.read_text().splitlines() if s.startswith('{')]
    if len(rows) != 1 or not isinstance(rows[0], dict) or not rows[0]:
        raise SystemExit(f"Malformed export in {log.name}")
    path = Path('calculator') / file
    if mode == 'export':
        exports[path] = next(s for s in log.read_text().splitlines() if s.startswith('{'))+'\n'
    elif json.loads(path.read_text()) != rows[0]:
        raise SystemExit(f"Stale calculator input {file}")
if mode == 'export' and len(exports) != 3:
    raise SystemExit('Missing calculator export')
for path, value in exports.items():
    path.write_text(value)
if mode in {'all', 'audit'}:
    claims = json.loads(Path('paper/claims.json').read_text())
    seen = (root / 'ClaimAudit.log').read_text()
    if Path('paper/statements.txt').read_text().strip() != seen.strip():
        raise SystemExit('The Lean statements have changed. Review the proof table and statements.txt.')
    import re
    archived = re.findall(r"^'([^']+)' (?:depends on axioms: |does not depend on any axioms$)", seen, re.M)
    expected = {t for row in claims for t in row['theorems']}
    if len(archived) != len(expected) or set(archived) != expected:
        raise SystemExit('The theorem lists in claims.json and ClaimAudit.lean disagree.')
    if any(row['id'] not in Path('paper/CLAIMS.md').read_text() for row in claims):
        raise SystemExit('An audit row is missing from CLAIMS.md')
    print(f"Verified {len(claims)} rows, {len(expected)} statements and their axiom reports.")
    cited = (root / 'PaperCitations436.log').read_text().splitlines()
    expected = [s for s in Path('paper/citations.txt').read_text().splitlines()
                if s.startswith('cited|') and not s.startswith('cited|Strip.')]
    if not expected or [s for s in cited if s.startswith('cited|')] != expected:
        raise SystemExit('Stale paper citations for Lean 4.36.')
    print(f'Checked {len(expected)} Lean 4.36 paper citations.')
PY
if [[ $mode == audit || $mode == all ]]; then
  python3 -B paper/citations.py
  python3 -B calculator/direct.py "$packets" "$out/direct" > "$out/direct.json"
  cmp calculator/expected-direct.json "$out/direct.json"
  for f in DirectPart{0,1,2,3} DirectTotal; do
    cmp "calculator/$f.lean" "$out/direct/$f.lean"
  done
  python3 -B calculator/right.py "$packets" "$out/right" > "$out/right.json"
  cmp calculator/expected-right.json "$out/right.json"
  for f in RightPart{0,1,2,3} RightTotal; do
    cmp "calculator/$f.lean" "$out/right/$f.lean"
  done
fi
