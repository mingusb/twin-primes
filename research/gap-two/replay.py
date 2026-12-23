"""Compile only the transitive imports of the cited all-factor results.

Run under the pinned analytic toolchain using calculator/close/replay.sh.
With --check-order, verify the checked-in inventory without a Lean install.
"""
from pathlib import Path
import argparse
import os
import re
import subprocess

ROOT = Path(__file__).resolve().parent


def order():
    found, live = [], set()

    def visit(name):
        if name in found:
            return
        if not re.fullmatch(r"[A-Za-z][A-Za-z0-9]*", name) or name in live:
            raise ValueError(f"Unknown or circular import {name}")
        live.add(name)
        source = (ROOT / (name + ".lean")).read_text()
        for mod in re.findall(r"^import\s+(\S+)", source, re.M):
            if mod != "Lean" and not mod.startswith(("Strip.", "MathlibNt.", "Mathlib.")):
                visit(mod)
        found.append(name)
        live.remove(name)

    visit("LiftCitations")
    if (ROOT / "modules.txt").read_text().splitlines() != found:
        raise ValueError("The module inventory and Lean imports disagree")
    return found


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check-order", action="store_true")
    parser.add_argument("--work", type=Path)
    parser.add_argument("--compiler", default="lean")
    args = parser.parse_args()
    modules = order()
    print(f"{len(modules)} all-factor modules", flush=True)
    if not args.check_order:
        if not args.work:
            parser.error("Supply --work with the output directory for the analytic build")
        work = args.work.resolve()
        work.mkdir(parents=True, exist_ok=True)
        env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(work), os.environ["LEAN_PATH"]]))
        for m in modules:
            print("Checking " + m, flush=True)
            run = subprocess.run([args.compiler, "-DwarningAsError=true", "-j2",
                "-o", str(work / (m + ".olean")), m + ".lean"], env=env, cwd=ROOT,
                stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
            (work / (m + ".log")).write_text(run.stdout)
            if run.returncode:
                raise SystemExit(run.stdout)
        cited = [x for x in run.stdout.splitlines() if x.startswith("cited|")]
        if not cited or cited != (ROOT.parents[1] / "paper/citations-lift.txt").read_text().splitlines():
            raise SystemExit("The emitted theorem names or axiom lists changed")
        print(f"Verified {len(cited)} citations to the all-factor proofs.")
