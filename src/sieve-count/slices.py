"""A second enclosure by successive one-variable integrations.

Uses no other project module. Computations are on integer numerators with
outward rounding. The coefficients, their recurrences and a uniform tail
bound are given in SLICE.md. Run with assertions enabled.
"""
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import product
from math import factorial, prod

DEN = 100000
LAMBDA = 12313
PLACES = 10**38
ORDER = 184
# We prove 0 <= z < 2/3 and take the comparison radius h = 9/10.
H = Fraction(9,10)

def upper(n,d):
    return -(-n//d)

def correction(v):
    a,b,c,d,_ = v
    pairs = (a+b)*(a+b-1)//2
    w = 4+int(not a)-3*a-3*b-2*c-d+pairs+a*c
    if a: w += a+b-1
    return max(0,-w)

@cache
def series(bounds,up):
    # B for a single lower endpoint is identically 1.
    if len(bounds)==1:
        return (PLACES,)+(0,)*(ORDER-1)
    total = [0]*ORDER
    for i in range(len(bounds)):
        smaller = bounds[:i]+bounds[i+1:]
        v = series(smaller,up)
        h = sum(smaller)
        # series B_smaller/(1-y), followed by multiplication
        # by lambda/(h-(h-lambda)*y) and one integration.
        prefix = last = 0
        for j in range(1,ORDER):
            prefix += v[j-1]
            q = LAMBDA*prefix + (h-LAMBDA)*last
            last = upper(q,h) if up else q//h
            total[j] += last
    return tuple([0]+[(upper(total[j],j) if up else total[j]//j)
                      for j in range(1,ORDER)])

@cache
def mass(bounds):
    v = DEN-sum(bounds)
    if v<=0: return (0,0)
    assert min(bounds)>=LAMBDA and v<2*LAMBDA
    d = v+LAMBDA
    a=b=0
    for p,q in zip(reversed(series(bounds,False)), reversed(series(bounds,True)), strict=True):
        a = p+(a*v)//d
        b = q+upper(b*v,d)
    k = len(bounds)
    tail = k*(H/(1-H))**(k-1) * (Fraction(v,d)/H)**ORDER
    return a,b+upper(PLACES*tail.numerator,tail.denominator)

def report(d=26400,e=27500):
    cuts=(12313,16300,21100,d,e,DEN)
    assert cuts==tuple(sorted(set(cuts)))
    terms=[]
    # Every feasible number has at most 8 factors. Enumerate multiplicities
    # directly, with no sorting of a generated factor list.
    for v in product(*(range(DEN//i+1) for i in cuts[:-1])):
        if not correction(v): continue
        bot=sum(i*n for i,n in zip(cuts[:-1],v,strict=True))
        top=sum(i*n for i,n in zip(cuts[1:],v,strict=True))
        if bot>DEN or top<DEN: continue
        assert 4<=sum(v)<=5
        profile=''.join(t*k for t,k in zip('ABCDE',v,strict=True))
        if bot==DEN or top==DEN:
            terms.append((profile,correction(v),0,0))
            continue
        # Expand one interval factor by factor, allowing cancellation.
        weights=Counter({():1})
        for i,n in enumerate(v):
            for _ in range(n):
                new=Counter()
                for l,r in weights.items():
                    new[l+(cuts[i],)] += r
                    new[l+(cuts[i+1],)] -= r
                weights=new
        ll=rr=0
        for l,r in weights.items():
            x,y=mass(l)
            ll+=r*(x if r>0 else y)
            rr+=r*(y if r>0 else x)
        div=prod(factorial(i) for i in v)
        assert rr>=ll>=0
        terms.append((profile,correction(v),ll//div,upper(rr,div)))
    return sorted(terms)

def enclosure(d=26400,e=27500):
    terms=report(d,e)
    return tuple(Fraction(sum(v[i]*v[1] for v in terms),PLACES) for i in [2,3])

if __name__=='__main__':
    if not __debug__: raise RuntimeError('Assertions must be enabled')
    for d,e in [(26400,27500),(26150,27500),(26100,27307)]:
        l,r=enclosure(d,e)
        print(d,e,len(report(d,e)),l*PLACES,r*PLACES,'units of 10^-38')
