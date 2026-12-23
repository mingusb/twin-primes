"""Reprice four-prime subboxes of the exact compensation V using prices1.csv."""
from fractions import Fraction as F
from functools import lru_cache
from math import factorial,prod
from collections import Counter
import csv,sys
from pathlib import Path
root=Path(__file__).resolve().parent
sys.path.insert(0,str(root.parent))
from simplex import integral,W
from patterns import gen,loss
from certify import endpoint

H=10**12
DEN=100000
BASE=3237328000000  # 3.237328
ERROR=10**21


def raw():
    with (root/'prices1.csv').open() as f:
        data=list(csv.DictReader(f))
    xp=[3246034000000]*1000
    for n,row in enumerate(data,80):
        assert int(row['n1000_min'])==n and int(row['n1000_max'])==n+1
        y=F(row['Kprime'])*H
        assert y.denominator==1
        xp[n]=int(y)
    assert len(data)==420
    assert max(xp[140:275])<=BASE
    assert max(xp[246:280])<=BASE
    return xp


@lru_cache(None)
def global_mass(c,t,d):
    assert 21000<=c<=21100 and c<t<d<=27500
    cuts=(12313,16300,c,t,d,DEN)
    for code in gen(cuts):
        if loss(code):
            assert sum(i<4 for i in code)>=3 and 4<=len(code)<=5
    return F(integral(cuts)[1],W)


def credit(c,t,d,step=100):
    cuts=(12313,16300,c,t,d,DEN)
    xp=raw()
    @lru_cache(None)
    def coeff(a,b):
        # Saving for any exponent in [a,b]/DEN.
        return BASE-max(xp[a//100:(b+99)//100])
    def split(j):
        lo,hi=cuts[j],cuts[j+1]
        assert j<4
        return [(l,min(l+step,hi)) for l in range(lo,hi,step)]
    gain=F(0)
    boxes=0
    for code in gen(cuts):
        mult=loss(code)
        if not mult or len(code)!=4:continue
        i,j,k,m=code
        assert k<4
        P,Q,S=map(split,(i,j,k))
        acc=0
        for a,b in P:
            g1=coeff(a,b)
            for e,f in Q:
                g2=max(g1,coeff(e,f),coeff(a+e,b+f))
                L=DEN-b-f
                U=DEN-a-e
                if U-S[0][0]<=cuts[m] or L-S[-1][1]>=cuts[m+1]:continue
                for y,z in S:
                    lo,hi=L-z,U-y
                    if hi>cuts[m+1] or lo<cuts[m]: continue
                    boxes+=1
                    g=max(g2,coeff(y,z),coeff(a+y,b+z),coeff(e+y,f+z),coeff(lo,hi),
                          coeff(lo+y,hi+z),coeff(lo+e,hi+f),coeff(lo+a,hi+b))
                    if g>0:
                        acc+=ERROR*g*(b-a)*(f-e)*(z-y)*DEN//(b*f*z*hi*H)
        gain+=F(mult*acc,ERROR*prod(factorial(q) for q in Counter(code).values()))
    return gain,boxes


if __name__=='__main__':
    if not __debug__:raise RuntimeError('Enable assertions')
    for c,t,d in ((21100,26400,27500),(21100,26100,27307),(21000,26231,27420)):
        m=global_mass(c,t,d)
        g,k=credit(c,t,d)
        print(c,t,d,'mass <=',endpoint(m,False),'credit >=',endpoint(g),'cells',k,
              'payment <=',endpoint(F(BASE,H)*m-g,False),flush=True)
