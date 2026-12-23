"""Generate kernel-checkable endpoint and individual credit totals.

Read the original blocks once. No sums of prime positions enter this calculation.
Run from the repository root with python3 -B calculator/direct.py PACKETS OUT.
"""
import argparse
from pathlib import Path
import re
import json
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src" / "brun"))
from ramp import K, packets
from refine import reward


def generate(path, out):
    out.mkdir(parents=True, exist_ok=True)
    parts = [["import DirectKernel", "import Table19", "open PrimeWindows.checks",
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
        amount = credit = 0
        for a, w, ns in packets(fn):
            if a != pos or w <= 0:
                raise ValueError("broken partition")
            for n in ns:
                amount += 2*K*n//(pos-1) + 1
                if pos >= 7*10**18:
                    credit += reward(pos, w, (n,))
                pos += w
            rows += len(ns)
        receipts[key] = (amount, credit)
        parts[i % len(parts)].append(
            f"theorem endpoint{key} : direct d{key} = ({amount},{credit}) := by decide +kernel")
    if pos != 10**19 or rows != 3960007:
        raise ValueError("end mismatch")
    total = []
    for i, part in enumerate(parts):
        (out / f"DirectPart{i}.lean").write_text("\n".join(part+["end Table19",""]))
        total.append(f"import DirectPart{i}")
    total += ["open PrimeWindows.checks", "namespace Table19", "",
              "theorem endpointJoin {s t : Book} {a b c d : Nat}",
              "    (h : direct s = (a,b)) (k : direct t = (c,d)) :",
              "    direct (.join s t) = (a+c,b+d) := by rw [direct,h,k]", ""]
    table = (path / "Table19.lean").read_text()
    for key, l, r in re.findall(r'^def d(Full[01][LR]*) := Book.join d(\w+) d(\w+)$', table, re.M):
        a,b = (x+y for x,y in zip(receipts[l],receipts[r]))
        receipts[key] = a,b
        total.append(f"theorem endpoint{key} : direct d{key} = ({a},{b}) := endpointJoin endpoint{l} endpoint{r}")
    total += ["#print axioms endpointFull0", "#print axioms endpointFull1", "end Table19", ""]
    (out/"DirectTotal.lean").write_text("\n".join(total))
    a,b = (x+y for x,y in zip(receipts["Full0"],receipts["Full1"]))
    return {"scale":K, "counts":rows, "raw":a, "smooth_credit":b,
            "remainder_above_prefix": a-b,
            "ceiling_with_original_inputs":1834700669442*10**18 + a-b + 2344526767*10**20}


if __name__ == "__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("packets",type=Path)
    p.add_argument("out",type=Path)
    args=p.parse_args()
    print(json.dumps(generate(args.packets,args.out),indent=2))
