"""Recompute the block and simultaneous residue certificates from their Lean witnesses.

The results are necessary under LocalScores and failure of a recurring
gap <=154. The Python check does not supply the distribution estimate.
"""
from ast import literal_eval
from fractions import Fraction as Q
from itertools import combinations_with_replacement, product
from math import isqrt, prod
import argparse
import json
import re

from spectrum import PRIMES, ROOT


def text(module):
    return (ROOT / (module + ".lean")).read_text()


def bundles():
    shapes = {}
    pat = (r"theorem shape(\d+) : Stencil (\[.*?\]) (\d+) := by\s+"
           r"apply make_stencil _ \((\[[0-9,]+\]) : List ℕ\).toFinset (\d+)")
    for name, rules, mask, seq, off in re.findall(pat, text('GapStencils')):
        d, a = int(off), set(json.loads(seq))
        assert len(a) == 33 and 0 <= min(a) <= max(a) <= d <= 154
        assert all((d-u) % 2 == 0 for u in a)
        assert int(mask) == sum(1 << ((d-u)//2) for u in a)
        tags = set()
        for p in PRIMES:
            v = set(range(p)) - {u % p for u in a}
            assert v
            if len(v) == 1 and p > 2:
                tags.add((p, (v.pop()-d) % p))
        assert tags == set(literal_eval(rules))
        shapes[int(name)] = (tags, int(mask))
    pat = (r"theorem atRow(\d+) : Fixed (\[.*?\]) (\d+) := by\s+"
           r"exact placed \(k := (\d+)\) shape(\d+)")
    shifts = {}
    for label, guard, moved, k, name in re.findall(pat, text('GapPlacements')):
        tags, mask = shapes[int(name)]
        k = int(k)
        assert 0 <= k <= 27 and int(moved) == mask << k
        assert int(moved) < 1 << 105
        for p, a in tags:
            if 210 % p == 0:
                assert (44 + 2*k) % p != a
            else:
                assert (p, (a-2*k) % p) in literal_eval(guard)
        shifts[int(label)] = (set(literal_eval(guard)), int(moved))
    guards = []
    used = set()
    for body in text("GapBundles").split("theorem bundle")[1:]:
        raw, masks = re.search(r"Breaks (\[.*?\]) := by\s+apply force (\[.*?\])", body).groups()
        guard, masks = set(literal_eval(raw)), json.loads(masks)
        ids = list(map(int, re.findall(r'fits_guard atRow(\d+)', body)))
        assert all(shifts[i][0] <= guard for i in ids)
        assert [shifts[i][1] for i in ids] == masks
        used.update(ids)
        # Check every putative pair, including the repeated-index case.
        for i,j in combinations_with_replacement(range(105), 2):
            bits = (1 << i) | (1 << j)
            assert any(m & bits == 0 for m in masks)
        guards.append(guard)
    assert set(shifts) == used
    assert len(shapes) == 18 and len(used) == 126 and len(guards) == 21
    assert all(q in (11, 13, 17) for g in guards for q, _ in g)
    minimum = min(sum(not g.intersection(zip((11,13,17), row)) for g in guards)
                  for row in product(range(11),range(13),range(17)))
    assert minimum > 0
    return dict(shapes=len(shapes), positions=len(used), bundles=len(guards),
                residue_cases=11*13*17, fewest_valid_bundles=minimum)


def roster():
    data = {}
    regex = r'def mark\d+ : Tag := ⟨(\d+),\((\[[\d,]+\]) : List ℕ\)'
    for label, raw in re.findall(regex, text("GapRoster")):
        h, a = set(json.loads(raw)), int(label)
        assert a not in data and 0 <= a < 30030
        assert len(h) == 34 and min(h) == 0 and max(h) == 156
        assert all(len({i % p for i in h}) < p for p in PRIMES)
        assert all((a+i) % p for p in PRIMES[:6] for i in h)
        data[a] = h
    assert len(data) == 20
    return data


def starts(data, primes):
    if len(set(primes)) != len(primes) or any(
            p <= 13 or any(p % k == 0 for k in range(2,isqrt(p)+1)) for p in primes):
        raise ValueError("Use distinct primes above 13, each fixed before the interval moves")
    per_row = [prod(p-len({i % p for i in h}) for p in primes) for h in data.values()]
    return dict(modulus=30030*prod(primes), classes=sum(per_row), contributions=per_row)


def counts(d, tables):
    if d < 208:
        raise ValueError("Use spectrum.py for cutoffs below 208")
    old = 6+(d-208)//156
    complete, rest = divmod(max(0, d-252),210)
    new = max(old,6+3*complete+rest//156)
    return dict(diameter=d, old_sizes=old, sizes=new,
                old_joint73=old+70, current_joint73=new+70,
                by_modulus={t["modulus"]: new+t["classes"]-1 for t in tables})


def charge():
    # All 34 marginal squares, rows 1 and 3 of the unrestricted comparison.
    a, b = Q("1.00442075"), Q(".23602687")
    low, high = Q("1.004420411563409463"), Q(".999999664309128073")
    lower = 8*((2*a-b)*low-a*a*high)/(34*33)
    limits = [Q(".0000062278165"),Q(".000011714549")]
    assert lower > Q(".00550296253")
    return dict(trace_floor_exact=str(lower), floor_per_million=str(lower*10**6),
                multiples=[lower//v for v in limits])


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Do not disable assertions")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--through", type=int, nargs="+", default=[208,252,461,462,1000,1000000])
    parser.add_argument("--extend", type=int, nargs="+")
    args = parser.parse_args()
    r = roster()
    tables = [starts(r, p) for p in [(),(73,),PRIMES[6:]]]
    assert [t["classes"] for t in tables] == [20,820,1836]
    if args.extend:
        tables.append(starts(r, args.extend))
    print(json.dumps(dict(assumptions=["LocalScores","no recurring gap through 154"],
                          cover=bundles(), classes=tables,
                          totals=[counts(d, tables) for d in args.through],
                          separate_trace_test=charge()), indent=2))
