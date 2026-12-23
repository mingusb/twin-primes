#!/usr/bin/env python3
"""Reject ambiguous source names and order the Lean 4.36 calculator imports."""
import argparse
from pathlib import Path
import re
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
SRC = ROOT / "src"
sys.path.insert(0, str(SRC))
from verify_proofs import inputs, ordered  # noqa: E402

# The 4.33 proof is a different build. Only its interface files also use 4.36.
BRIDGE = ("Spec TripleSpec SurvivorSpec SurvivorRosser SurvivorSupport SurvivorWeights "
          "SurvivorClaim JointSpec LevelSpec").split()
PACKETS = {"Table19", "TableCredit"}
IMPORT = re.compile(r"^(?:public\s+)?import\s+(\S+)", re.M)


def insert(sources, name, path):
    if name in sources or name in PACKETS:
        prior = sources.get(name, "generated Brun data")
        raise ValueError(f"Duplicate Lean name {name} in {path} and {prior}")
    if not re.fullmatch(r"[A-Za-z][A-Za-z0-9_.]*", name) or path.is_symlink():
        raise ValueError(f"Unexpected module {path}")
    sources[name] = path


def catalog():
    sources = inputs()
    ordered(sources)
    for path in sorted((SRC / "brun").glob("*.lean")):
        insert(sources, path.stem, path)
    for name in BRIDGE:
        insert(sources, "Strip." + name, HERE / "close" / "Strip" / (name + ".lean"))
    for path in sorted(HERE.glob("*.lean")):
        insert(sources, path.stem, path)
    insert(sources, "PaperCitations436", ROOT / "paper" / "PaperCitations436.lean")
    return sources


def plan(sources, targets):
    done, stack, order = set(), [], []

    def visit(name):
        if name in done or name in PACKETS:
            return
        if name in stack:
            raise ValueError("Import cycle " + " -> ".join(stack[stack.index(name):] + [name]))
        if name not in sources:
            raise ValueError("Missing module " + " -> ".join(stack + [name]))
        stack.append(name)
        path = sources[name]
        for dep in IMPORT.findall(path.read_text()):
            if dep.split(".")[0] not in {"Mathlib", "Lean", "Std", "Init"}:
                visit(dep)
        stack.pop()
        done.add(name)
        order.append(name)

    for name in targets:
        visit(name)
    return order


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", nargs="?", choices=["check", "core", "export", "audit", "all"], default="check")
    args = parser.parse_args()
    sources = catalog()
    full = plan(sources, sources)
    # Track packet dependencies transitively, including dependencies
    # introduced by a newly added proof. Core and export do not need the census.
    paid = PACKETS.copy()
    for name in full:
        path = sources[name]
        if path.parent == SRC / "brun" or paid.intersection(IMPORT.findall(path.read_text())):
            paid.add(name)
    exports = ["Export", "LiveExport", "WeightDigitsExport"]
    if paid.intersection(exports):
        raise ValueError("A browser export unexpectedly needs a packet")
    if args.mode == "check":
        print(f"Checked {len(full)} unique modules. No circular imports or missing local sources.")
        return
    targets = {
        "audit": ["ClaimAudit", "PaperCitations436", *exports],
        "export": exports,
        "core": [n for n in full if sources[n].parent == HERE and n not in paid],
        "all": [n for n in full if sources[n].parent == HERE or n == "PaperCitations436"],
    }[args.mode]
    for name in plan(sources, targets):
        path = sources[name]
        if path.parent in (HERE, HERE / "close" / "Strip", ROOT / "paper"):
            print(name, path.relative_to(ROOT), sep="\t")
        elif path.parent == SRC / "brun":
            print(name, "packets", sep="\t")


if __name__ == "__main__":
    try:
        main()
    except (ValueError, FileNotFoundError) as problem:
        sys.exit(str(problem))
