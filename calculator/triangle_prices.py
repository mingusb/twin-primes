"""Exact upper sums for an explicitly hypothetical three-factor estimate.

No analytic distribution hypothesis is inferred here. Source, scope and
normalization are in strategy.md. Uses only the standard Python library.
"""
from fractions import Fraction as Q
from functools import cache
import json

def triangles(a):
    assert Q(1,4)<=a<=Q(2,7)
    A,B,C=(Q(1,3),)*2,(a,a),(a,(1-a)/2)
    D,E,F,G=(Q(5,16),)*2,(a,Q(5,8)-a),(Q(2,7),)*2,(a,1-5*a/2)
    return [(A,C,D),(E,D,C),(D,E,G),(D,F,G),(B,F,G)]

def area(t):
    (x,y),(u,v),(r,s)=t
    return abs((u-x)*(s-y)-(r-x)*(v-y))/2

def split(t):
    a,b,c=t
    d,e,f=[tuple((x+y)/2 for x,y in zip(i,j)) for i,j in [(a,b),(b,c),(c,a)]]
    return ((a,d,f),(d,b,e),(f,e,c),(d,e,f))

@cache
def density(pt):
    x,y=pt
    z=1-x-y
    assert 0<x<=y<=z
    level=max(min(1-w,(2+3*w)/5) for w in (x,y,z))
    return 1/(x*y*z),level

def charge(t,price=None):
    # Within any one triangle the optimizing branch is affine.
    d=[density(p) for p in t]
    candidates=[sum(2*g/b for g,b in d)]
    if price is not None:
        candidates.append(price*sum(g for g,b in d))
    return area(t)*min(candidates)/3

def bounds(a,depth,price):
    ts=triangles(a)
    assert sum(map(area,ts))==(1-3*a)**2/12
    # Verify the asserted optimal branch at all original vertices.
    for i,t in enumerate(ts):
        for pt in t:
            x,y=pt
            z=1-x-y
            assert density(pt)[1]==((2+3*z)/5 if i<2 else 1-z if i<4 else (2+3*y)/5)
    previous=None
    for k in range(depth+1):
        exact=sum(charge(t,price) for t in ts)
        assert previous is None or exact<=previous
        previous=exact
        yield exact
        if k<depth: ts=[child for t in ts for child in split(t)]

def log_bounds(x):
    assert 1<=x<=3
    z=(x-1)/(x+1)
    v=2*sum(z**j/j for j in range(1,102,2))
    return v,v+2*z**103/(103*(1-z*z))

def survivor(a):
    # Conditional marked-sieve input, valid only in the model described.
    assert Q(1,4)<=a<=Q(4,15)
    return Q(7,2)*log_bounds(Q(3))[0]-4*log_bounds(Q(2))[1]-2*log_bounds(3*a/(2-5*a))[1]

def decimal(x,up=False):
    n=10**9
    k=-((-n*x)//1) if up else n*x//1
    return f'{k//n}.{k%n:09d}'

def run(depth=4):
    output={}
    for a in [Q(1,4),Q(13,50),Q(4,15)]:
        bare=list(bounds(a,depth,None))
        capped=list(bounds(a,depth,Q('3.26566')))
        assert all(y<=x for x,y in zip(bare,capped))
        if a==Q(4,15):
            assert bare[0]==Q(4429954328156327,14339850940800000)
        h=survivor(a)
        output[str(a)]=dict(survivorFloor=decimal(h),
            directCeilings=[decimal(x,True) for x in bare],
            withOptionalBoxPrice=[decimal(x,True) for x in capped])
    # Separate, conditional coefficient choices for the 99/101 strip.
    # Each needs an estimate on that precise population. A bound on a
    # different strip is not a substitute. See CloseStrip.lean.
    quarter=output['1/4']
    quarter['unmarkedFloor']=decimal(Q(7,2)*log_bounds(Q(9,7))[0])
    quarter['closeCeilings']=[decimal(k*log_bounds(Q(101,99))[1],True) for k in [
        Q(4),Q('3.40017'),Q(3929839217556685433665497,2**80),Q('3.246034')]]
    assert quarter['closeCeilings'][-1]=='0.064922845'
    return output

if __name__=='__main__' and not __debug__:
    raise SystemExit('Checks require Python assertions.')

if __name__=='__main__':
    print(json.dumps(run(),indent=2))
