"""Replay the universal block certificate and propagate fixed-cutoff counts."""
import argparse
from ast import literal_eval
from functools import lru_cache
from math import isqrt
import json
import re
from spectrum import ROOT, PRIMES, check


def rows():
    src = (ROOT / "GapCoverRows.lean").read_text()
    rule = (r"theorem extends\d+ : Extends (\[.*?\]) := by\s+"
            r"apply extension_check _ \((\[[\d,]+\]) : List ℕ\).toFinset (\d+)")
    for raw, seq, off in re.findall(rule, src):
        tags, cluster, d = tuple(literal_eval(raw)), json.loads(seq), int(off)
        assert len(set(cluster)) == 33 and 0 <= min(cluster) <= max(cluster) <= d <= 154
        blocked = []
        for p in PRIMES:
            missing = set(range(p)) - {u % p for u in cluster}
            assert missing
            if len(missing) == 1 and p > 2:
                blocked.append((p, (missing.pop() - d) % p))
        assert tuple(blocked) == tags
        yield tags


@lru_cache(None)
def unavoidable(rules):
    """Empty family can fail. A rule without exceptions can never fail."""
    if not rules:
        return False
    if () in rules:
        return True
    head, *tail = rules
    return all(unavoidable(tuple(tuple(e for e in row if e[0] != p)
                                 for row in tail if (p, a) not in row))
               for p, a in head)


def profile(d, p, seeds):
    if d < 208:
        raise ValueError("Use spectrum.py for smaller diameters")
    if p < 73 or any(p % i == 0 for i in range(2, isqrt(p)+1)):
        raise ValueError("Choose a prime at least 73")
    sizes = 6 + (d-208)//156
    best = max((s["minimum"] + (d-b)//156, b)
               for b, s in seeds.items() if b <= d)
    assert best[0] >= sizes
    # Since p > 13, the two endpoint exclusions are distinct.
    labels = p-2
    return dict(diameter=d, required_sizes=sizes, starts_mod_p=labels,
                minimum_starts=sizes+labels-1, outside_one_class=sizes+labels-2,
                larger_width_must_cost_less_than=sizes-6 if d>208 else None,
                best_from_profile=best[0], seed_diameter=best[1])


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--prime", type=int, default=73)
    ap.add_argument("--through", type=int, nargs="+", default=[208, 364, 1000, 1000000])
    args = ap.parse_args()
    R = tuple(rows())
    assert len(R) == 17 and unavoidable(R)
    seeds = {int(k): s for k, s in check(set())["profile"].items()}
    result = dict(scope="Each fixed cutoff and prime, every sufficiently late relative interval",
                  assumptions=["LocalScores", "no recurring gap through 154"],
                  prime=args.prime, patterns=len(R),
                  comparison="Additional starts needed outside one class versus diameter 208",
                  rows=[profile(d, args.prime, seeds) for d in args.through])
    print(json.dumps(result, indent=2))
