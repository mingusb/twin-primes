#!/usr/bin/env python3
"""Reuse the relevant declarations under the prime-gap library's Lean pin.

No proof or hypothesis is edited. Extract whole declarations from the main
project, replacing the broad import chains with the direct dependencies below.
The resulting independent build must elaborate the conclusions in one kernel.
"""
from pathlib import Path
import argparse

ROOT = Path(__file__).resolve().parents[2]


def piece(name, *spans, close=None):
    choices = [ROOT / s / (name + ".lean") for s in ("src", "calculator")]
    path, = [p for p in choices if p.is_file()]
    lines = path.read_text().splitlines()
    marks = []
    for first, last in spans or [(2, len(lines))]:
        if first < 1 or first > last or last > len(lines):
            raise ValueError((path, first, last))
        marks += [f"-- {path.relative_to(ROOT)} lines {first}–{last}",
                  *lines[first-1:last]]
    if close:
        marks += ["end", "end PrimeWindows.Gap." + close]
    return "\n".join(marks) + "\n\n"


def stage(out):
    out.mkdir(exist_ok=True, parents=True)
    base = (
        "import Mathlib\n\n"
        + piece("GapRecord", (8, 50), (75, 75))
        + piece("GapResidue", (7, 44), (74, 77), close="Progression")
        + piece("GapLocalScore", (7, 16), close="Progression")
        + piece("GapPresieve", (3, 78), close="Progression")
        + piece("GapTaggedPair", (7, 19), close="Progression")
        + piece("GapOmit") + piece("GapSelect")
        + piece("GapDelta", (7, 24), (41, 130), close="Extract")
        + piece("GapScale", (5, 9), (16, 46), close="Extract")
        + piece("GapPreceded", (6, 13), (19, 55), (78, 96), close="Extract")
        + piece("OneProgression", (7, 42), close="OneProgression")
    )
    (out/"WindowBase.lean").write_text(base)
    table = (
        "import WindowBase\n\n" + piece("Overlap") + piece("Weighted50")
        + piece("CountForms", (9, 11), (19, 21), (68, 105), close="Extract.Counts")
        + piece("ResidueCover", (3, 39), close="Extract.Modular")
        + piece("CyclicCover") + piece("TriadLower")
        + piece("SevenLedger", (3, 25), close="Extract.Modular")
        + piece("TriadCount", (4, 77), (84, 86))
    )
    (out/"WindowTable.lean").write_text(table)
    ordinary = ("import WindowTable\n\n" + piece("AfterDyadic", (3, len((ROOT / "calculator/AfterDyadic.lean").read_text().splitlines())))
                + piece("ResidueBarrier"))
    (out/"WindowCount.lean").write_text(ordinary)
    mirror = ("import WindowCount\n\n" + "".join(piece("Triad"+s) for s in (
        "Budget", "Mirror", "Fibres", "Swap", "Reject", "Result")))
    (out/"WindowRefined.lean").write_text(mirror)
    (out/"PairedShifts.lean").write_text("import WindowRefined\n" + piece("PairedShifts"))
    for name in ("PairedResidues", "PairBudget"):
        (out/f"{name}.lean").write_bytes((ROOT/"calculator"/f"{name}.lean").read_bytes())


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("out", type=Path)
    stage(parser.parse_args().out)
