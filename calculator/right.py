"""Generate kernel-checkable right-endpoint lower totals.

Read the original blocks once. No sums of prime positions enter this calculation.
Run from the repository root with python3 -B calculator/right.py PACKETS OUT.
"""
import argparse
from pathlib import Path
import re
import json
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src" / "brun"))
from ramp import K, packets


def generate(path, out):
    out.mkdir(parents=True, exist_ok=True)
    parts = [["import RightKernel", "import Table19", "open PrimeWindows.checks",
              "namespace Table19", "set_option maxHeartbeats 120000000",
              "set_option maxRecDepth 30000", ""] for _ in range(4)]
    receipts = {}
    pos = 10**17
    rows = 0
    data = sorted(path.glob("TallyS[01]G*.lean"))
    if len(data) != 123:
        raise ValueError("expected both decades and 123 input packets")
    for i, fn in enumerate(data):
        key = fn.stem[5:]
        amount = 0
        for a, w, ns in packets(fn):
            if a != pos or w <= 0:
                raise ValueError("broken partition")
            for n in ns:
                pos += w
                amount += 2*K*n//pos
            rows += len(ns)
        receipts[key] = amount
        parts[i % len(parts)].append(
            f"theorem rightTotal{key} : rightPrice d{key} = {amount} := by decide +kernel")
    if pos != 10**19 or rows != 3960007:
        raise ValueError("end mismatch")
    total = []
    for i, part in enumerate(parts):
        (out / f"RightPart{i}.lean").write_text("\n".join(part+["end Table19",""]))
        total.append(f"import RightPart{i}")
    total += ["open PrimeWindows.checks", "namespace Table19", "",
              "theorem rightTotalJoin {s t : Book} {a b : Nat}",
              "    (h : rightPrice s = a) (k : rightPrice t = b) :",
              "    rightPrice (.join s t) = a+b := by rw [rightPrice,h,k]", ""]
    table = (path / "Table19.lean").read_text()
    for key, l, r in re.findall(r'^def d(Full[01][LR]*) := Book.join d(\w+) d(\w+)$', table, re.M):
        a = receipts[l] + receipts[r]
        receipts[key] = a
        total.append(f"theorem rightTotal{key} : rightPrice d{key} = {a} := rightTotalJoin rightTotal{l} rightTotal{r}")
    total += ["#print axioms rightTotalFull0", "#print axioms rightTotalFull1", "end Table19", ""]
    (out/"RightTotal.lean").write_text("\n".join(total))
    a, b = receipts["Full0"], receipts["Full1"]
    return {"scale":K, "counts":rows, "first":a, "second":b, "total":a+b,
            "lower_with_original_start":1834700669441*10**18 + a+b}


if __name__ == "__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("packets",type=Path)
    p.add_argument("out",type=Path)
    args=p.parse_args()
    print(json.dumps(generate(args.packets,args.out),indent=2))
