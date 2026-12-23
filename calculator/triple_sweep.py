"""Exact tradeoff between distribution level and the three-factor cap at 3/11.

This computes what a distribution theorem would BUY. It does not supply one.
At each vertex p let g=1/(xyz), d=best local level. For a ceiling t, the
price is 2g/min(t,d). Once grouped by d, the integrated upper sum on every
interval between consecutive levels is exactly A+B/t, B >= 0. Its inverse
is rational. No floating-point tolerances or scans over sampled levels.
"""
from fractions import Fraction as Q
from functools import cache
import json
from triangle_prices import area, bounds, density, split, triangles

A = Q(3, 11)
LOW, HIGH = Q(1, 2), Q(5, 8)
TARGET = next(bounds(A, 0, None))   # ChenCosts.triplePrice
MASS_LO, MASS_HI = Q('0.3048057866006')/4, Q('0.3048057866013')/4
CAP = Q('0.304805786602')          # Strip.Triple.explicit
NEAR = Q('0.08000266684')          # Strip.Joint.near_bound
SUPPLY = Q('0.65318')              # conditional on survivor estimate
GRID = 10**9


def decimal(x, digits=12, up=True):
    n = 10**digits
    k = -((-n*x)//1) if up else n*x//1
    return ('-' if k < 0 else '') + f'{abs(k)//n}.{abs(k)%n:0{digits}d}'


def weights(ts):
    out = {}
    total = 0
    for tri in ts:
        a = area(tri)
        total += a
        assert a > 0
        for pt in tri:
            g, d = density(pt)
            assert LOW < d <= HIGH
            out[d] = out.get(d, 0) + (2*a/3)*g
    assert total == (1-3*A)**2/12
    return out


def charge_at(w, t):
    return sum(c / min(d, t) for d, c in w.items())


def boundary(w, target):
    """First t with charge <= target, or None if even HIGH fails."""
    if charge_at(w, HIGH) > target:
        return None
    if charge_at(w, LOW) <= target:
        return LOW
    nodes = sorted({LOW, HIGH, *w})
    left, right = 0, len(nodes)-1
    while right > left+1:
        mid = (left+right)//2
        if charge_at(w, nodes[mid]) > target:
            left = mid
        else:
            right = mid
    d0, d1 = nodes[left], nodes[right]
    fixed = sum(c/d for d, c in w.items() if d <= d0)
    moving = sum(c for d, c in w.items() if d > d0)
    assert moving > 0 and fixed < target
    t = moving / (target-fixed)
    assert d0 < t <= d1 and charge_at(w, t) == target
    return t


def first_tick(w, target, strict=False):
    t = boundary(w, target)
    if t is None:
        return None
    passes = (lambda p: p < target) if strict else (lambda p: p <= target)
    k = -((-t*GRID)//1)
    if not passes(charge_at(w, Q(k, GRID))):
        k += 1
    if k > HIGH*GRID:
        assert not passes(charge_at(w, HIGH))
        return None
    assert passes(charge_at(w, Q(k, GRID)))
    assert k == LOW*GRID or not passes(charge_at(w, Q(k-1, GRID)))
    return decimal(Q(k, GRID), 9)


def coefficient(t):
    """Two rational bounds for 2 log(11t/3 - 1)/t, ordinary Rosser main term."""
    assert Q(6,11) <= t <= HIGH
    z = (11*t-6)/(11*t)
    assert 0 <= z <= Q(7,55)
    lo = 4/t*sum(z**j/j for j in range(1,26,2))
    hi = lo + 4/t*z**27/(27*(1-z*z))
    return lo, hi


def first_joint(w=None):
    """First 1e-9 step where the main term exceeds D+5N.

    Zero signed error here is a stress test. The sign at the two adjacent
    ticks is certified, even accounting for all omitted log-series terms.
    """
    def sign(k):
        t = Q(k, GRID)
        lo, hi = coefficient(t)
        cost = (CAP if w is None else charge_at(w, t)) + 5*NEAR
        if lo > cost:
            return True
        assert hi <= cost
        return False
    l, r = 6*GRID//11+1, 5*GRID//8
    assert not sign(l) and sign(r)
    while r-l > 1:
        m = (l+r)//2
        if sign(m): r = m
        else: l = m
    assert not sign(r-1) and sign(r)
    return decimal(Q(r, GRID), 9)


def ordinary(t):
    """Fixed t, proven triple and near caps. Error E is signed, in M units."""
    lo, hi = coefficient(Q(t))
    h = decimal(lo, 12, False)
    assert Q(h) < lo <= hi
    p = Q(h)-CAP
    return dict(level=t, supply=h, ceiling=decimal(hi),
        margin=decimal(p-5*NEAR, 12, False), pool=decimal(p, 12, False),
        farShare=decimal(1-NEAR/p, 12, False), farAmount=decimal(p-NEAR, 12, False),
        sign=decimal(1-2*CAP/Q(h), 12, False), score=decimal(3*Q(h)-4*CAP, 12, False),
        fourFactors=Q(t) < Q(27,44))


@cache
def run(depth=5):
    if not __debug__:
        raise RuntimeError("Assertions required")
    assert 0 <= depth <= 7
    ts = triangles(A)
    rows = []
    previous = {}
    probes = ['0.5','0.6','0.61','0.6125','0.613','0.61302','0.615','0.625']
    for k in range(depth+1):
        w = weights(ts)
        exact = {s: charge_at(w, Q(s)) for s in probes}
        assert len(ts) == 5*4**k
        assert all(exact[s] <= previous[s] for s in previous)
        assert k or exact['0.625'] == TARGET
        assert exact['0.5'] > 4*MASS_LO
        assert all(v > 0 for v in w.values())
        assert max(w) == HIGH
        assert all(x >= y for x,y in zip(exact.values(),list(exact.values())[1:]))
        # The price target and the weaker strict inequality G > 5N
        # are distinct. Here the latter assumes the stated survivor floor.
        rows.append(dict(pieces=len(ts), levels=len(w),
            first=first_tick(w, TARGET), firstJoint=first_joint(w),
            firstFive=first_tick(w, SUPPLY-5*NEAR, strict=True),
            caps={s:decimal(x) for s,x in exact.items()},
            meets=[s for s,x in exact.items() if x <= TARGET]))
        previous = exact
        if k < depth:
            ts = [u for tri in ts for u in split(tri)]
    return dict(cutoff=str(A), target=str(TARGET), targetUpper=decimal(TARGET),
        provedCap=decimal(CAP), closeCap=decimal(NEAR), trialSupply=decimal(SUPPLY),
        reductionFloor=decimal(100*(1-TARGET/CAP), 8, False),
        uniformLevelLo=decimal(2*MASS_LO/TARGET,12,False),
        uniformLevelHi=decimal(2*MASS_HI/TARGET),
        uniformPriceLo=decimal(TARGET/MASS_HI,12,False),
        uniformPriceHi=decimal(TARGET/MASS_LO),
        fromLevel='0.5', toLevel='0.625', grid=GRID, ticks=(depth+1)*(GRID//8+1),
        ordinary=[ordinary(s) for s in ['0.61','0.611','0.612','0.613','0.613636363','0.615','0.625']],
        firstOrdinary=first_joint(), rows=rows, analyticStatus='Only the baseline three-factor cap and the close-product cap are proved. The level changes and survivor floor are hypotheses.')


if __name__ == '__main__':
    print(json.dumps(run(), indent=2))
