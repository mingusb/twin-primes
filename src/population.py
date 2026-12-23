"""Finite diagnostic for the population of Li and Liu, arXiv:2606.05224v2,
(1.10). These are cumulative counts. We label by exact sieving and
factor enumeration solely to measure selectivity. A surviving prime is
accounted for via Fermat's theorem. The program supplies no asymptotic input.
"""
from __future__ import annotations
from collections import Counter
from math import isqrt
import numpy as np

from prefix_mine import primes_to


def floor_ratio_power(n, a, b):
    """Largest integer r satisfying r^b <= n^a. Uses arbitrary precision."""
    if not (type(n) is type(a) is type(b) is int and n >= 1 and 0 < a <= b):
        raise ValueError('Expected n >= 1, 0 < a <= b')
    low, high, power = 1, n+1, n**a
    while low+1 < high:
        mid = (low+high)//2
        if mid**b <= power:
            low = mid
        else:
            high = mid
    return low


def counted(x, primes, u, v):
    """Generate each factor pair once using r<q, with no floating point."""
    ceiling = floor_ratio_power(x+2,u,u+v)
    for r in map(int, np.flatnonzero(primes[:ceiling+1])):
        low = r+1
        upper = (x+2)//r
        if low > upper or upper**u < r**v:
            continue
        # The exponent tests are on Python integers even when q^u exceeds 2^63.
        while low < upper:
            t = (low+upper)//2
            if t**u < r**v:
                low = t+1
            else:
                upper = t
        high = (x+2)//r
        q = np.flatnonzero(primes[low:high+1])+low
        p = r*q-2
        yield r, p[primes[p]]


def diagnostic(x, prime, u, v, powers):
    """Assign each composite to the first prime base exposing it.
    Testing through r always suffices since r|n, r<n.
    """
    labels = [Counter() for _ in powers]
    witnesses = {}
    bases = list(map(int,np.flatnonzero(prime[:isqrt(x+2)+1])))
    for r,starts in counted(x,prime,u,v):
        for p0 in starts:
            p = int(p0)
            n = p+2
            for b in bases:
                if pow(b,n-1,n)!=1:
                    j = max(powers[0],(p-1).bit_length())
                    if b>r:
                        raise ArithmeticError('Witness passed its cofactor')
                    labels[j-powers[0]][b] += 1
                    witnesses[b] = min(p,witnesses.get(b,p))
                    break
            else:
                raise ArithmeticError('A composite passed all bases through r')
    return labels,witnesses


def study(first=12,last=24,*,u=3,v=4):
    if not all(type(a) is int for a in [first,last,u,v]) or not (0 < u < v and 2<=first<=last<62):
        raise ValueError('Expected integer 0 < u < v, 2 <= first <= last < 62')
    xs = range(first,last+1)
    prime = primes_to(2**last+2)
    errors,wit = diagnostic(2**last,prime,u,v,xs)
    cb, rows = Counter(), []
    for j,added in zip(xs,errors,strict=True):
        X = 2**j
        cb.update(added)
        twins = int(np.count_nonzero(prime[1:X+1] & prime[3:X+3]))
        total = twins+sum(cb.values())
        # These are the actual cutoffs from RangeTransfer and ExactRange.
        # The quantitative theorem has a lower size threshold. We do not
        # invoke it here. The finite test is independently label-checked.
        height = floor_ratio_power(X+2,u,u+v).bit_length()-1
        menu = 1 << (2*max(1,(16*height).bit_length()))
        actual = twins+sum(n for b,n in cb.items() if b>menu)
        row = dict(X=X, twin_starts=twins, pool=total,
                   first_rejection={str(k):cb[k] for k in sorted(cb)},
                   shorter_cutoff=menu,shorter_survivors=actual,
                   survival_comparison=total<=isqrt(X)*actual)
        if (u,v)==(3,4):
            long = (32*(X+2).bit_length())**4
            if any(b>long for b in cb):
                raise ArithmeticError('Unexpected composite survivor at the exact cutoff')
            row.update(exact_cutoff=long, fourth_power_survivors=twins)
        rows.append(row)
    return dict(u=u,v=v,windows=rows,first_example={str(k):wit[k] for k in sorted(wit)})


if __name__ == '__main__':
    import argparse,json
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--first',type=int,default=12)
    p.add_argument('--last',type=int,default=24)
    p.add_argument('--u',type=int,default=3)
    p.add_argument('--v',type=int,default=4)
    a=p.parse_args()
    print(json.dumps(study(a.first,a.last,u=a.u,v=a.v),indent=2))
