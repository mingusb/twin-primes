"""Recompute low-threshold losses, using integer arithmetic throughout.

The profile data come from the pinned PDF (knots.py). The analytic inputs
of GapLowTransfer and the unrestricted weighted-pair test remain separate.
"""
import argparse
import json
import re
from math import isqrt
from pathlib import Path
from fractions import Fraction as F

import knots
import slices

ROOT = Path(__file__).resolve().parents[1]
tb = knots.tb
gm = slices.gm

T = 10**9
K = 10**12
Y = 286600000
Q = 10**15


def up(n, d):
    return (n+d-1)//d


def raw(cs, i, t):
    c0,c1,c2,c3 = cs[i]
    e,f = t-10**7,t+10**7
    u,v = f*f,e*e
    x = 2*c0*f*u+2*c1*e*u+c2*(3*v-u)*f+c3*(5*v-3*u)*e
    b,c = Y+164*t,10*Y+t
    a = 23680632001327476*(Y*(982*c+180*b))*x
    d = 2*10**33*b*c*f*u
    return up(a*a*K,d*d)


def grid_cells():
    cuts = [F(7000000)*F(25,27)**i for i in range(1,108)]
    top = [up(t.numerator,t.denominator) for t in cuts[:15]]
    top.append(top[-1])
    bottom = [a-1 for a in top[:-1]]+[0]
    grid = [0]
    while grid[-1]<Y:
        grid.append(min(Y,grid[-1]+(grid[-1]+1000000)//75))
    grid = sorted(set(grid+bottom+[2*a for a in top]))
    for i,t in enumerate(cuts):
        assert bottom[min(15,i)]<=t<=top[min(15,i)]
    return top,bottom,grid


def table(text, name):
    r = re.search(r'def '+name+r' : List ℕ := (\[[\d,\s]+\])',text)
    assert r, name
    return json.loads(r[1])


def evaluate(text):
    ref = knots.calculate(text)
    cs,V,U = tb.controls(text)[:3]
    top,bottom,grid = grid_cells()
    assert grid == table((ROOT/'GapSumGrid.lean').read_text(),'points')
    ws = []
    p = Q
    # The two exponential bounds are proved in GapTilt.
    for j in range(300):
        ws.append(up(p*39210560847679,Q))
        p = up(p*960789439152326,Q)
    vv = [max(map(abs,v)) for v in V]
    uu = [max(map(abs,u)) for u in U]
    dd = [max([abs(z) for z in v[94:]]+[abs(z-e) for z,e in zip(v[78:95],u[78:],strict=True)])
          for v,u in zip(V,U,strict=True)]
    cols = [[0]*3 for _ in top]
    steps = '\n'.join((ROOT/f'GapSumPart{j}.lean').read_text() for j in range(4))
    roots = (ROOT/'GapRenewalSums.lean').read_text()
    for i in range(13):
        tail = {Y:0}
        for j in range(len(grid)-2,-1,-1):
            a,b = grid[j],grid[j+1]
            tail[a] = tail[b]+raw(cs,i,a)*(b-a)
        values = []
        for a,b in zip(top,bottom,strict=True):
            head = up(a*(sum(w*raw(cs,i,j*a//375) for j,w in enumerate(ws))+p*900*K),Q)
            rest = tail[b]-418*tail[2*a]//1000
            values.append(up(head+rest,T*15))
        assert values == table(steps, f'steps{i+1}')
        upper = table(roots, f'upper{i+1}')
        for j,(m,g) in enumerate(zip(values,upper,strict=True)):
            assert g == up(isqrt(m**33)+1,10**174)
            assert m**33 <= (g*10**174)**2
            for k,v in enumerate((vv,uu,dd)):
                cols[j][k] += v[i]*g
    fees = [sum(r[k]**2*(1 if j<15 else 92) for j,r in enumerate(cols)) for k in range(3)]
    caps = [up(c*65360000000*10**17,10**78) for c in fees]
    low = [F(x,10**11) for x in caps] + list(map(F,ref['lower_cuts'][3:]))
    assert all(v<=F(u) for v,u in zip(low,ref['lower_cuts'],strict=True))
    score = slices.evaluate(low,slices.rows(text)[1])
    assert F(score['score_margin'])>F('17.58982')
    assert F(score['mass_margin'])>F('16.582467')
    return dict(source=ref['source'],sha256=ref['sha256'],cells=len(grid)-1,
                bounds_per_profile=len(top),profiles=len(cs),
                low_groups=[1]*15+[92],ceilings=caps,units='millionths',
                lower_cuts=[gm.up(v,11) for v in low],prices=score,
                conditions='GapLowTransfer accepts evidence for each integral and the sieve loss comparison. The weighted pair upper bound is missing.')


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('pdf')
    parser.add_argument('--check',action='store_true')
    args = parser.parse_args()
    result = evaluate(tb.read(args.pdf))
    if args.check:
        assert result == json.loads((ROOT/'evidence/gap_renewal.json').read_text())
        print('Verified 208 moment bounds and their rounded powers.')
    else:
        print(json.dumps(result,indent=2))
