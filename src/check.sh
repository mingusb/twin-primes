#!/usr/bin/env bash
# From a Lake environment with the pinned dependencies available.
set -euo pipefail
cd "$(dirname "$0")"
sha256sum --quiet --check sources.sha256
export LEAN_PATH="$PWD${LEAN_PATH:+:$LEAN_PATH}"
python3 -B - <<'PY'
from verify_proofs import ordered,inputs,LEAN_REV
import subprocess
version=subprocess.check_output(['lean','--version'],text=True)
if LEAN_REV not in version:
    raise SystemExit('Use the Lean version from lean-toolchain')
sources=inputs()
order=ordered(sources)
for i,name in enumerate(order,1):
    f=sources[name]
    print(f'{i}/{len(order)} {name}',flush=True)
    subprocess.run(['lean','-j2','-DElab.async=false','-DwarningAsError=true',
                    '-o',str(f.with_suffix('.olean')),str(f)],check=True)
PY
if [[ "${1:-}" == '--replay' ]]; then
    if test -f replay.log; then
        exec python3 -B verify_proofs.py
    fi
    exec python3 -B verify_proofs.py --new-snapshot
fi
