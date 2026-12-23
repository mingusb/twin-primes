"""Compute the implications of the actual Lean gap witnesses.

The optional exclusions are hypothetical. Each must be justified in Lean
before it can be used in a theorem about primes. Only the finite list of
constraints is optimized. This is not a search through all prime patterns.
"""
from functools import lru_cache
from pathlib import Path
import argparse
import json
import re

ROOT = Path(__file__).resolve().parents[1]
PRIMES = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31)


def read_proofs():
    records = {}
    for module in ["GapFive", "GapSix"]:
        code = (ROOT / (module + ".lean")).read_text()
        pattern = (r"theorem (\w+Row\d+) : Witness (\d+) (\[[\d,]+\]) := by\s+"
                   r"refine ⟨\((\[[\d,]+\]) : List ℕ\).toFinset,")
        for name, cap, raw, marked in re.findall(pattern, code):
            edge, seq = tuple(json.loads(raw)), json.loads(marked)
            assert sorted(set(seq)) == seq and len(seq) == 34 and seq[0] == 0
            assert seq[-1] <= int(cap) < 312
            assert all(len({n % p for n in seq}) < p for p in PRIMES)
            assert sorted({n-m for n in seq for m in seq if n-m >= 156}) == list(edge)
            assert edge not in records
            records[edge] = (name, seq)
        orig = re.search(r"def \w+Rows : List \(List ℕ\) := (\[.*?\])\n\n", code, re.S)
        rows = [tuple(c) for c in json.loads(orig.group(1))]
        assert len(rows) == {"GapFive": 11, "GapSix": 22}[module]
        assert all(e in records for e in rows)
    return records, rows


def minimum(rows, excluded=()):
    """Return the shortest list meeting each row, or None if impossible."""
    r = {tuple(d for d in edge if d not in excluded) for edge in rows}
    if () in r:
        return None
    r = tuple(sorted(r, key=lambda e: (len(e), e)))
    @lru_cache(None)
    def solve(todo):
        if not todo:
            return ()
        return min((tuple(sorted((d, *solve(tuple(e for e in todo if d not in e)))))
                    for d in todo[0]), key=lambda a: (len(a), a))
    return solve(r)


def check(excluded):
    rules, group = read_proofs()
    levels = {}
    for d, count in [(156, 1), (162, 2), (174, 3), (184, 4), (186, 5), (208, 6)]:
        active = [e for e in rules if max(e) <= d]
        plain = minimum(active)
        assert len(plain) == count
        improved = minimum(active, excluded)
        assert improved is None or len(improved) >= len(plain)
        levels[d] = {"minimum": len(improved) if improved is not None else None,
                     "example": improved, "tests": len(active)}
    needed = minimum(rules, excluded)
    return {"status": "hypothetical exclusions" if excluded else "finite implications",
            "assumptions": ["DHL 34", "no infinitely recurring consecutive gap at most 154"],
            "excluded": sorted(excluded),
            "sets": len(rules), "profile": levels,
            "conflict": needed is None,
            "six_gap_witness": [rules[e][0] for e in group],
            "single_extra_exclusions": {
                v: None if (g := minimum(rules, set(excluded) | {v})) is None else len(g)
                for v in sorted({d for r in rules for d in r} - set(excluded))}}


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions required")
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--suppose-absent", type=int, nargs="+", default=[])
    args = ap.parse_args()
    print(json.dumps(check(set(args.suppose_absent)), indent=2))
