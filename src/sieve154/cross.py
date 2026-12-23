"""Read seven border entries and check upper prices with exact fractions.

Run with the same Song--Yue PDF as projection.py. The last pivot
also gives the best price within this particular relaxation. The
moments in the last step remain analytic inputs.
"""
from fractions import Fraction as F
from pathlib import Path
import json
import re
import sys

import tables as tb
import gap_margin as gm
import patch
import projection


def border(matrix, name):
    indices = [(i, j) for i in (0, 48, 96, 97) for j in (96, 97) if i <= j]
    assert all(matrix[i][j] == matrix[j][i] == 0
               for i in range(96) if i not in (0, 48) for j in (96, 97))
    data = [F(matrix[i][j], tb.DEN) for i, j in indices]
    lean = (Path(__file__).resolve().parent.parent / 'GapEndpointPrice.lean').read_text()
    block = re.search(r'def ' + name + r' : Border :=\s+⟨([^⟩]+)⟩', lean)[1]
    assert list(map(F, block.split(','))) == data
    return data


def price(data, k, value):
    a, b, c, d, e, f, g = data
    t = k - 1
    A, B, C = t*(e-k)-c*c, t*f-c*(d-k), t*(a+k)
    D, E, F0 = t*(g+k)-(d-k)**2, t*b, t*(F(value)-t)
    pivot = A*D-B**2
    det = pivot*(A*F0-C**2)-(A*E-B*C)**2
    assert A > 0 and pivot > 0 and det >= 0
    least = t+(C**2+(A*E-B*C)**2/pivot)/(t*A)
    assert least <= F(value)
    return dict(max_hits=k, price_upper=value, min_price_lower=gm.lo(least, 14),
                last_test=str(det))


def evaluate(text):
    rows = []
    result = projection.calculate(text)
    for name, mats, p, w, small, all_marks, floor in (
        ('source', tb.matrices(text), '.9553671275858655', '.95536081653125',
         '1.013365524', '58.484896', '.0000062278165'),
        ('changed', patch.patch(text), result['numerator_lower'], result['denominator_upper'],
         '1.013393385', '58.533419', '.000011714549'),
    ):
        assert all(tb.pivots(matrix) == 98 for matrix in mats)
        data = border(mats[0], name)
        margin = F(p)-F(w)-2*F('1e-14')
        assert margin > F(small)*F(floor)
        if name == 'source':
            assert margin > F(all_marks)*F('.0000001079')
        rows.append(dict(weights=name, entries=[str(x) for x in data],
                         tests=[price(data, 2, small), price(data, 34, all_marks)],
                         double_energy_floor=floor, all_energy_floor=gm.lo(margin/F(all_marks), 14)))
    return dict(source=tb.SOURCE, sha256=tb.SHA, cases=rows,
                meaning='Minimum mass in one unrestricted square on multiple hits; '
                        'the two-hit version assumes no later gap below 156. '
                        'All rows use the stated analytic inputs.')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    print(json.dumps(evaluate(tb.read(sys.argv[1])), indent=2))
