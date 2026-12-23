#!/usr/bin/env python3
"""Cross-check the extension independently with ktprime, using smaller blocks.

Supply the pinned upstream TwinPrime.cpp. This builds its numeric portion
and our two-integer entry point in a temporary directory. It does not
incorporate the upstream shell or interactive program.
"""
import argparse
import concurrent.futures
import csv
import hashlib
from pathlib import Path
import re
import subprocess
import sys
import tempfile
from extension import FIRST, STEP, BLOCKS, FIELDS

REV = "b6a08390755913f3d4b6ee7110510f08a9cb78bc"
DIGEST = "fa03cb4655aecbee6b6c8414587e51ee83b4d1810459d54c716fb55c78d4d4ae"
PARTS = 16
RUNNER = r'''#include <cerrno>
int main(int argc, char **argv) {
  if (argc != 3) return 2;
  errno = 0;
  char *e1=nullptr, *e2=nullptr;
  auto start = strtoull(argv[1],&e1,10);
  auto last = strtoull(argv[2],&e2,10);
  if (errno || *e1 || *e2 || start >= last) return 3;
  initPrime(SIEVE_SIZE);
  Config.Flag = Config.Progress = 0;
  auto result = doSieve(start,last,nullptr);
  printf("count=%llu\n", (unsigned long long) result);
}
'''


def build(folder, source):
    data = source.read_bytes()
    if hashlib.sha256(data).hexdigest() != DIGEST:
        raise ValueError(f"Wrong source. Use ktprime/ktprime at {REV}")
    cut = data.index(b"static void fixRangeTest(")
    (folder/"experiment.cc").write_bytes(data[:cut]+RUNNER.encode())
    subprocess.run(["g++","-std=c++17","-O3","-fno-strict-aliasing","-fwrapv",
                    "-march=native","experiment.cc","-o","compare"],cwd=folder,check=True)
    return folder/"compare"


def count(exe, lo, hi):
    out = subprocess.check_output([exe,str(lo),str(hi)],text=True)
    hits = re.findall(r"^count=(\d+)$",out,re.M)
    if len(hits) != 1:
        raise ValueError(f"Bad count output at {lo}")
    return int(hits[0])


def run(source, jobs, check):
    expected = None
    if check:
        with check.open(newline="") as f:
            rows = list(csv.reader(f))
        if not rows or rows[0] != FIELDS or len(rows) != BLOCKS+1:
            raise ValueError("Not a full extension table")
        expected = rows[1:]
    with tempfile.TemporaryDirectory() as tmp:
        exe = build(Path(tmp),source)
        if count(exe,1,1_000_000) != 8169 or count(exe,FIRST,FIRST+10**10) != 6895846:
            raise ValueError("Control failed")
        step = STEP // PARTS
        if step*PARTS != STEP or step%6 or FIRST%6 != 4:
            raise ValueError("Splits must not break a pair")
        writer = csv.writer(sys.stdout,lineterminator="\n")
        writer.writerow(FIELDS)
        sys.stdout.flush()
        with concurrent.futures.ThreadPoolExecutor(jobs) as pool:
            def piece(i):
                lo = FIRST+i*step
                return count(exe,lo,lo+step)
            values = iter(pool.map(piece,range(PARTS*BLOCKS)))
            for k in range(BLOCKS):
                lo = FIRST+k*STEP
                parts = [next(values) for _ in range(PARTS)]
                row = [lo,lo+STEP,sum(parts)]
                print(lo,*parts,file=sys.stderr,flush=True)
                if expected is not None and list(map(str,row)) != expected[k]:
                    raise ValueError(f"Different count at {lo}")
                writer.writerow(row)
                sys.stdout.flush()


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("source",type=Path)
    cli.add_argument("--check",type=Path)
    cli.add_argument("--jobs",type=int,default=2)
    opt = cli.parse_args()
    if opt.jobs < 1:
        cli.error("Specify a positive worker count")
    run(opt.source,opt.jobs,opt.check)
