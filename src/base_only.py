"""Use no divisibility or primality labels in the Fermat screen.
The sieve of Eratosthenes below is a separate finite ground-truth audit.
The Lean cofactor argument in SingleFermat applies to this first test alone.
"""
from __future__ import annotations
from hashlib import sha256
import numpy as np

from prefix_mine import primes_to
from sieve_mine import Item, screen_masks


def mask(top, base, candidates=None):
    out = np.zeros(top+1,dtype=bool)
    xs = range(2,top+1) if candidates is None else map(int,np.flatnonzero(candidates))
    for n in xs:
        if base%n == 0 or pow(base,n-1,n)==1:
            out[n] = True
    return out


def count(ok,x):
    return int(np.count_nonzero(ok[x+1:2*x+1] & ok[x+3:2*x+3]))


def study(a=12,b=24,check=17,*,direct=True):
    if not all(type(x) is int for x in (a,b,check)) or not 2<=a<=check<=b:
        raise ValueError('Expected powers 2 <= first <= check <= last')
    limit = 2**(b+1)+2
    two = mask(limit,2)
    both = mask(limit,3,two)
    if direct:
        n = 2**(check+1)+2
        methods = [Item('Base '+str(t),'SieveFusion.same_test','SieveFusion',
                        'SieveFusion.fermat','screen',(t,)) for t in (2,3)]
        first,extra = [np.frombuffer(x,dtype=np.bool_) for x in screen_masks(methods,n)]
        if not (np.array_equal(first,two[:n+1]) and np.array_equal(first & extra,both[:n+1])):
            raise ArithmeticError('Different decisions in Lean and Python')
    primes = primes_to(limit)
    if (primes & ~both).any() or (both & ~two).any():
        raise ArithmeticError('Monotonicity or prime safety check failed')
    rows=[]
    for j in range(a,b+1):
        x = 2**j
        t, s, r = (count(test,x) for test in (primes,two,both))
        rows.append(dict(X=x,true=t,base2=s,base23=r,extra2=s-t,extra23=r-t))
    return dict(verified_through=2**(check+1)+2 if direct else None,
                checksums=[sha256(z.tobytes()).hexdigest() for z in (primes,two,both)],
                windows=rows)


if __name__=='__main__':
    import json
    print(json.dumps(study(),indent=2))
