"""Reprice the two disjoint sources of loss using SY Table A.4.

Inputs remain estimates on limiting masses. Reproduces the arithmetic
in GapPartition, GapSplitScore, GapSplit154 and GapLossEnvelope.
"""
from fractions import Fraction as Q
import json
import re
import sys

import projection as pj

gm = pj.gm
M = 10**6


def rows(text):
    # A.4 names the rows R 1 through R 5 and gives both radii.
    found = re.findall(r'^ *R +(\d) +([0-9.e+-]+) +([0-9.e+-]+) +'
                       r'([0-9.e+-]+) +([0-9.e+-]+) *$', text, re.M)
    expected = [line.split() for line in gm.raw.splitlines()]
    assert [line[0] for line in found] == list('12345')
    assert [list(line[1:]) for line in found] == expected
    left, right = [], []
    for i, line in enumerate(expected):
        a, b, c, h = map(Q, line)
        left.append(Q(gm.up(M*(a+b), 11)))
        # Only the last two grid entries include exp(1).
        div = 1 if i < 3 else gm.exp_lo(Q(1))
        right.append(Q(gm.up(M*(c+h+Q('1e-10'))/div, 11)))
    return left, right


def roots(row):
    return [Q(gm.up(gm.up_root(34 * row[i] * row[i+3]), 10)) for i in range(2)]


def evaluate(left, right):
    # The effect of any further narrowing of either set of mass bounds.
    v,u,f,_,_ = [a+b for a,b in zip(left, right, strict=True)]
    linear = 2*sum(roots(left) + roots(right))
    penalty = Q('.15952747')*v + Q('1.23965617')*u + Q('2.463935')*f
    debit = Q('47.71119679817067')*v + Q('63.47128479430591')*u + Q('47.78367129657263')*f
    p = Q('.95551662473790042') - (linear + penalty)/M - gm.trunc
    w = Q('.955004324912873') + Q('.000001919495508154') + debit/M
    return dict(linear_charge=gm.up(linear, 10), quadratic_charge=gm.up(penalty, 12),
                debit=gm.up(debit, 12), score_margin=gm.ppm(p,w),
                mass_margin=gm.lo((p-w-Q('2e-14'))*M/Q('1.013393385'),9))


def calculate(text):
    old = pj.calculate(text)
    left, right = rows(text)
    out = evaluate(left, right)
    assert Q(out['linear_charge']) <= Q('129.447796568')
    p = Q('.95537267635115')
    w = Q(old['denominator_upper'])
    assert gm.trunc+p+Q(out['linear_charge'])/M+Q('.000008627213629') <= Q('.95551662473790042')
    assert (1+Q('12.74917')/M)*w < p
    assert Q('12.019079')*Q('1.013393385')/M+Q('2e-14') < p-w
    assert Q('457.85') * Q('12.019079') < Q('5502.96253')
    return dict(source=old['source'],sha256=old['sha256'],
                units="millionths of the indicated normalization",
                premise="Separate controls for low failures and grid-only failures on the same roots",
                low=[gm.up(v,11) for v in left], grid=[gm.up(v,11) for v in right],
                ceilings=[gm.up(b,10) for b in roots(left) + roots(right)],
                variable_prices=out, previous_allowance=old['sufficient_net_price_ppm'],
                score_allowance="12.74917", pair_mass_allowance="12.019079",
                missing=old['missing'])


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    print(json.dumps(calculate(pj.tb.read(sys.argv[1])), indent=2))
