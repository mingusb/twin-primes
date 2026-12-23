"""Independent finite checks on the 34-mark certificates and the comparison.
Run from any directory. Only Python's standard library is needed.
"""
from argparse import ArgumentParser
from itertools import combinations
from pathlib import Path
import re
import json
import math

ROOT = Path(__file__).resolve().parents[1]
# Ju, Hexagon 2612.00999v2, p. 30, Sec. 5, T37.
T37 = [0, 360, 720, 900, 1080, 1200, 1260, 1320, 1350, 1440, 1500, 1530,
       1560, 1620, 1680, 1710, 1728, 1740, 1860, 1872, 1890, 1920, 1944,
       1980, 2040, 2070, 2100, 2160, 2250, 2280, 2340, 2400, 2520, 2700,
       2880, 3240, 3600]
PS = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31]


def largest(n):
    assert n > 0
    p = 1
    for q in range(2, math.isqrt(n) + 1):
        while n % q == 0:
            n //= q
            p = q
    return max(p, n)


def verify(marks, limit):
    assert len(marks) == len(set(marks)) and marks == sorted(marks)
    assert marks[0] == 0
    assert 34 <= len(marks) <= 37
    missing = {str(p): min(set(range(p)) - {n % p for n in marks})
               for p in PS + ([37] if len(marks) == 37 else [])}
    edges = [b-a for a, b in combinations(marks, 2)]
    assert max(map(largest, edges)) <= limit
    return missing, edges


def evidence():
    verify(T37, 37)
    t35 = [h-360 for h in T37 if h not in (0, 1500)]
    verify(t35, 31)
    assert max(t35) == 3240
    row = []
    for name in ('GapFriable31', 'GapFriable47', 'GapFriable73'):
        s = (ROOT / (name + '.lean')).read_text()
        for r, term in re.findall(r'def set(\d+) : Finset ℕ := (\[[\d,]+\])', s):
            marks, r = json.loads(term), int(r)
            d = marks[-1]
            assert f'theorem marks{r} : Shape {r} {d} set{r}' in s
            missing, edges = verify(marks, r)
            assert len(edges) == 561 and max(map(largest, edges)) == r
            allowed = sorted({g for g in edges if g >= 156})
            row.append(dict(bound=r, diameter=d, module=name, positions=marks,
                            missing=missing, distinct=len(set(edges)),
                            copies_156=edges.count(156), if_no_154=allowed))
    assert len(row) == 11
    src = (ROOT / 'GapFortyOne.lean').read_text()
    tight = json.loads(re.search(r'def tight41 : Finset ℕ := (\[[\d,]+\])', src)[1])
    assert 'theorem better41 : Shape 41 1080 tight41' in src and tight[-1] == 1080
    missing, edges = verify(tight, 41)
    assert len(edges) == 561 and max(map(largest, edges)) == 41
    row.append(dict(bound=41, diameter=1080, module='GapFortyOne', positions=tight,
                    missing=missing, distinct=len(set(edges)), copies_156=edges.count(156),
                    if_no_154=sorted({g for g in edges if g >= 156})))
    assert row[0]['positions'] == [t for t in T37 if t not in (1944,3240,3600)]
    # Directly recompute the least number of sizes meeting all twelve rows
    # in the 154 alternative. This tests only these rows.
    assert 156 not in row[0]['if_no_154'] and row[10]['if_no_154'] == [156]
    assert all(156 in a['if_no_154'] or 162 in a['if_no_154'] for a in row)
    return dict(source='https://hexagonmath.org/pdf/2612.00999v2#page=30',
                input='https://hexagonmath.org/pdf/2612.03065#page=248',
                status='Primes need not be consecutive for DHL 34. Consecutive statements use LocalScores.',
                pairs_checked=len(row)*561, printed_common_ceiling=3240,
                smallest_hitting_set_for_these_patterns=[156,162], rows=row)


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--check', action='store_true')
    args = parser.parse_args()
    report = evidence()
    if args.check:
        assert report == json.loads((ROOT / 'evidence/gap_friable.json').read_text())
        print('OK', report['pairs_checked'], 'pairs')
    else:
        print(json.dumps(report, indent=2))
