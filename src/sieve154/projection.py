"""Replay the projected score with exact fractions from the pinned source.

The text of Song and Yue supplies the analytic inputs. This program
checks the 889 transcribed prices, all 34 deletion charges and the
outward arithmetic. It does not establish a bound on prime correlations.
"""
from fractions import Fraction as F
from pathlib import Path
import json
import re
import sys

import tables as tb
import gap_margin as gm
import patch

ROOT = Path(__file__).resolve().parent.parent
THETA, SLOPE = F(587, 1000), F(707, 1000)
INNER, OUTER = F('.106504069'), F('.21275809')
COST = F('1.041293')


def printed_prices(text):
    section = text[text.index('Table A.17: Nonzero'):text.index('Table A.19: Sums')]
    prices = {}
    for i, z in re.findall(r'\bA +(\d{4}) +(\d+)', section):
        assert int(i) not in prices
        prices[int(i)] = int(z)
    assert set(prices) == set(range(2588, 3478)) - {3190}
    prices[3190] = 0
    lean = (ROOT / 'GapPriceTable.lean').read_text()
    names = re.search(r'def prices : List ℕ :=\s+(.+?)\n\ndef check', lean, re.S)[1]
    out = []
    for tag in re.split(r'\s+\+\+\s+', names):
        start = int(tag.removeprefix('run'))
        assert start == 2588 + len(out)
        entry = re.search(r'def ' + tag + r' : List ℕ := \[([\d\s,]+)\]', lean)
        out += list(map(int, entry[1].split(',')))
    assert len(out) == len(prices)
    assert all(z == prices[i] for i, z in enumerate(out, 2588))
    return {i: F(z, 10**20) for i, z in prices.items()}


def projection(text):
    P = printed_prices(text)
    assert gm.X == F('.0599995') + 94*F('.0021581')
    assert gm.X < 3189*gm.d
    def rate(i):
        s = (i - 1)*gm.d
        end, c = (gm.X, P[i]+1-1/THETA) if i < 3190 else (gm.Y, P[i]-THETA)
        return max(0, c)*(end-s)/s, i
    inner, i = max(rate(l) for l in P if l < 3190)
    outer, j = max(rate(l) for l in P if l >= 3190)
    assert inner <= INNER and outer <= OUTER
    assert gm.L <= COST
    cu, cg = 33*gm.X*INNER, 33*gm.Y*OUTER
    assert cu <= F('.923859930') and cg <= F('2.012223464')
    exact = [(THETA-1)*COST + (1-SLOPE)*cg,
             (1/THETA-1)*COST + cu + SLOPE*(SLOPE-1)*cg,
             COST + SLOPE*cg]
    rounded = list(map(F, ('.15952747', '1.23965617', '2.463935')))
    # Collect terms first. Replacing v by an upper bound inside a
    # negative multiple would reverse the direction of the inequality.
    assert all(0 < a <= b for a,b in zip(exact, rounded, strict=True))
    masses = list(map(F, ('.00000319310303589', '.00000112791846810', '.00000272718025913')))
    assert all(a <= b for a,b in zip([gm.v,gm.u,gm.f], masses, strict=True))
    quad = sum(a*b for a,b in zip(rounded, masses, strict=True))
    assert quad <= F('.000008627213629')
    return dict(nonzero_prices=len(P)-1, inserted_zero=3190,
                dominant_rows=[i,j], price_per_length=[gm.up(inner,12),gm.up(outer,12)],
                theta=str(THETA), projection=str(SLOPE),
                charged_multipliers=[gm.up(a,12) for a in exact],
                old_quadratic=gm.up(gm.quadratic), new_quadratic=gm.up(quad))


def calculate(text):
    stages = projection(text)
    tb.errors(text)
    proof = patch.charge(text)
    # Lemmas 3.1079, 3.1082 and 3.1085, before final decimal padding.
    finite = F('953429.466')+F('1530.669')+F('1.25')*gm.finite
    cross = F('1.53')+F('1.25')*(F('.001')+F('.0968')+F('.508')+F('4e-6')*F('1.382'))
    long = F('1.25')*(F('1.425')+F('.0305')+F('.00002477'))
    ordinary = (finite+cross+long)/10**6
    assert ordinary <= F('.955004324912873') < gm.j0
    assert F(proof['full_upper']) <= F('.000001919495508154')
    assert F(proof['discarded_upper']) <= F('.000354251886724')
    assert gm.base >= F('.95551662473790042') and gm.linear <= F('.000129756406')
    num = F('.95551662473790042')-F('.000129756406')-F('.000008627213629')-gm.trunc
    den = ordinary + F(proof['full_upper']) + F(proof['discarded_upper'])
    n0, d0 = F('.95537236774172'), F('.955360496295106')
    assert n0 <= num and den <= d0 and d0*F('1.0000124261') < n0
    return dict(source=tb.SOURCE, sha256=tb.SHA,
                interpretation='Conditional score margin, not a new recurring gap bound.',
                safety_factor='1.25', coefficient_inputs=stages,
                ordinary_upper=gm.up(ordinary,15), numerator_lower=gm.lo(n0,14),
                denominator_upper=gm.up(d0,15),
                margin_ppm=gm.ppm(n0,d0),
                previous_ppm=proof['excess_ppm_lower'],
                sufficient_net_price_ppm='12.4261',
                missing='An arbitrarily late upper bound on the cost of true consecutive endpoints minus the empty-start credit.')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    print(json.dumps(calculate(tb.read(sys.argv[1])), indent=2))
