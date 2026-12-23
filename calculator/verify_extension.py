#!/usr/bin/env python3
"""Cross-check the archived counts and the integers used by RightObserved.

This compares two observations. It does not certify primality or completeness.
"""
import csv
from pathlib import Path
import re

from extension import BLOCKS, FIELDS, FIRST, STEP
from recount import PARTS

HERE = Path(__file__).resolve().parent


def require(condition, text):
    if not condition:
        raise ValueError(text)


def verify(folder=HERE):
    with (folder/"extension.csv").open(newline="") as data:
        reader = csv.reader(data)
        require(next(reader, None) == FIELDS, "Unexpected CSV header")
        table = [tuple(map(int, row)) for row in reader]
    details = (folder/"recount.txt").read_text().splitlines()
    require(len(details) == len(table) == BLOCKS, "Incomplete count")
    require(STEP % PARTS == 0 and (STEP // PARTS) % 6 == 0 and FIRST % 6 == 4,
            "A cut could split a pair")
    ns = []
    scaled = 0
    for i, ((left, right, n), line) in enumerate(zip(table, details)):
        require((left, right) == (FIRST+i*STEP, FIRST+(i+1)*STEP), f"Bad block {i}")
        start, *pieces = map(int, line.split())
        require(start == left and len(pieces) == PARTS, f"Bad subdivision {i}")
        require(min(pieces) >= 0 and sum(pieces) == n, f"Disagreement in block {i}")
        ns.append(n)
        scaled += 2*10**30*n // right
    lean = (folder/"RightObserved.lean").read_text()
    values = re.search(r"def survey : List ℕ :=\s*\[([\d,\s]+)\]", lean)
    require(values and ns == list(map(int, values[1].split(","))), "Different Lean input")
    for lhs, total in [("survey.length", len(ns)), ("survey.sum", sum(ns)),
                       ("exactTotal survey", scaled)]:
        require(f"{lhs} = {total} := by decide +kernel" in lean, f"Wrong {lhs}")
    print(f"{sum(ns):,} measured pairs in {len(ns)} blocks, "
          f"{len(ns)*PARTS} subcounts, scaled lower credit {scaled}")


if __name__ == "__main__":
    verify()
