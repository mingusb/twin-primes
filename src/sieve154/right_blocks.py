"""Regenerate all 44 rows and count the matching block classes.

These checks are independent of the Lean verification. They use the
same fixed modulus as the previous 75,276-class calculation.
"""
from functools import cache
from math import prod
from pathlib import Path
import json
import re


HERE = Path(__file__).resolve().parent.parent
SMALL = (2, 3, 5, 7, 11, 13)
EXTRA = (17, 19, 23, 29, 31, 73)
MOVE = (73, 31, 29, 23, 19, 17, 11, 7, 5)


def generate():
    # Since 156 is divisible by 2, 3 and 13, avoid zero there even
    # before asking where the distant endpoint will be.
    masks = {tuple(range(0, 155, 2))}
    for p in SMALL[1:]:
        masks = {tuple(t for t in xs if t % p != r) for xs in masks for r in range(p)}
        masks = {u for u in masks if len(u) >= 33}
    out = []
    for u in masks:
        if len(u) != 33:
            continue
        if any(len({t % p for t in u}) == p for p in EXTRA):
            continue
        a = 0
        for p in SMALL:
            misses = set(range(p)) - {-v % p for v in u}
            assert len(misses) == 1
            m = prod(SMALL) // p
            a += m * pow(m, -1, p) * misses.pop()
        a %= prod(SMALL)
        if all(a % p != 0 for p in (2, 3, 13)):
            out.append((a, u))
    return sorted(out)


@cache
def limits(moduli, n):
    if not moduli:
        return (n, n)
    if n <= 1:
        return (0, n)
    p, rest = moduli[0], moduli[1:]
    lower, upper = limits(rest, n)
    return (max(0, lower - limits(rest, (n+p-1)//p)[1]),
            upper - limits(rest, n//p)[0])


def receipt(earlier):
    rows = generate()
    assert len(rows) == len({a for a, _ in rows}) == 44
    text = (HERE / 'GapBlockRoster.lean').read_text()
    tags = [(int(a), tuple(json.loads(u))) for a, u in re.findall(
        r'def pack\d+ : Tag :=\s*⟨(\d+),\((\[[\d,]+\])', text)]
    assert tags == rows
    assert prod(SMALL + EXTRA) == 14640915779490
    assert set(SMALL + EXTRA) - {2, 3, 13} == set(MOVE)
    assert all((a+h) % p != 0 for a, u in rows for p in SMALL for h in u)
    row_counts = {str(a): prod(p-len({h % p for h in u}) for p in EXTRA) for a, u in rows}
    classes = sum(row_counts.values())
    n = (1000000-156)//156
    assert n == 6409 and 312+156*(n-1) == 999960
    lo, hi = limits(MOVE, n)
    # Check the recursion directly on small instances with full periods.
    for ps in ((3,), (5, 3), (7, 5, 3)):
        for length in range(1, 26):
            l, u = limits(ps, length)
            for a in range(prod(ps)):
                work = sum(all((a+j) % p for p in ps) for j in range(length))
                assert l <= work <= u
    long = lo * classes
    assert (classes, lo, hi, long) == (191760, 3084, 3199, 591387840)
    made = long+earlier['joint_classes']['classes']
    assert made == 591463116
    return dict(modulus=prod(SMALL + EXTRA), clusters=len(rows), translations=row_counts,
                classes=classes, blocks=n, surviving_per_class=[lo, hi],
                old_labels=n*(73-34), required_labels=long, label_gain=long-n*(73-34),
                longer_starts=long, all_starts=made,
                outside_one_class=made-1, preceding_starts=long,
                exclusion_from_prime_total=made-1+long,
                gain_over_last_near_cap=made-earlier['larger_modulus_starts'],
                gain_over_last_prime_cap=made-1+long-earlier['total_prime_exclusions'],
                assumptions='LocalScores and only finitely many consecutive gaps through 154.',
                guaranteed_positive_gain_in_limiting_score=False)
