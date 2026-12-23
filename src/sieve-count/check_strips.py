"""Cross-check all 43 signed masses at Ibarra's enlarged cutoff.

Use python3 -B sieve-count/check_strips.py from the root. No online step.
All numbers compared here are rational. Analytic distribution estimates
are inputs to the application of these masses, not checked by this script.
"""
from pathlib import Path
from fractions import Fraction as F
import json
from simplex import slab, W
from patterns import gen, loss, name
import slices

def report():
    cuts = (12313, 16300, 21100, 26400, 27500, 100000)
    left = {name(c): (loss(c), *slab(c, cuts)) for c in gen(cuts) if loss(c)}
    right = list(slices.report(cuts[3], cuts[4]))
    assert len(left) == len(right) == 43
    rows = []
    A = slices.PLACES
    for index, price, lo, hi in right:
        units, first, last = left.pop(index)
        assert units == price and 0 < units and 0 <= lo <= hi
        assert first*A <= lo*W <= hi*W <= last*A
        rows.append(dict(pattern=index, weight=units, lower=str(lo), upper=str(hi),
                         first_lower=str(first), first_upper=str(last)))
    assert not left
    lower = sum(v*lo for _,v,lo,_ in right)
    upper = sum(v*hi for _,v,_,hi in right)
    assert F(upper,A) < F('0.195338893222') < F('0.195422655864')
    assert F(lower,A) > F('0.195338893221')
    return dict(cuts=cuts, denominator=str(A), first_denominator=str(W),
                input='Ibarra 10.5281/zenodo.24545780 (9.1) and Section 10.1',
                scope='Negative-weight mass before the primality test',
                first='simplex.slab', second='slices.report',
                weighted_lower=str(lower), weighted_upper=str(upper), cells=rows)

if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("This audit requires enabled assertions")
    r = report()
    target = Path(__file__).resolve().parent.parent / 'evidence' / 'pair_strips.json'
    target.write_text(json.dumps(r, indent=2)+'\n')
    print(len(r['cells']), r['weighted_lower'], r['weighted_upper'], r['denominator'])
