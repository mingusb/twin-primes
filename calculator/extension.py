#!/usr/bin/env python3
"""Count disjoint blocks just above 10^19 with primesieve 13.0.

A count is an empirical input. The proof only needs a lower bound on the
total. The bounds are inclusive and every shared endpoint is composite.
Pass --check FILE to compare a new run to a saved CSV line by line.
"""
import argparse
import csv
from pathlib import Path
import re
import subprocess
import sys

FIRST = 10**19
STEP = 3*10**12
BLOCKS = 20
FIELDS = ["start", "stop", "pairs"]


def run(exe, threads, check):
    version = subprocess.check_output([exe, "--version"], text=True).splitlines()[0]
    if not re.match(r"^primesieve 13\.0(?:,| |$)", version):
        raise ValueError(f"Unexpected version {version}")
    def count(a,b):
        text = subprocess.check_output([exe,str(a),str(b),"-c2","-q",f"-t{threads}"],
                                       text=True, timeout=7200).strip()
        if not text.isdecimal():
            raise ValueError("Expected just a pair count")
        return int(text)
    if count(1,1_000_000) != 8169:
        raise ValueError("Small control failed")
    expected = None
    if check:
        with check.open(newline="") as f:
            saved = csv.reader(f)
            if next(saved) != FIELDS:
                raise ValueError("Wrong header")
            expected = list(saved)
        if len(expected) != BLOCKS:
            raise ValueError("Incomplete comparison file")
    writer = csv.writer(sys.stdout,lineterminator="\n")
    writer.writerow(FIELDS)
    sys.stdout.flush()
    for i in range(BLOCKS):
        a = FIRST+i*STEP
        b = a+STEP
        row = [a,b,count(a,b)]
        if expected is not None and list(map(str,row)) != expected[i]:
            raise ValueError(f"Different result in block {i+1}")
        writer.writerow(row)
        sys.stdout.flush()


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--primesieve",default="primesieve")
    cli.add_argument("--threads",type=int,default=4)
    cli.add_argument("--check",type=Path)
    opt = cli.parse_args()
    if opt.threads < 1:
        cli.error("Specify a positive thread count")
    run(opt.primesieve, opt.threads, opt.check)
