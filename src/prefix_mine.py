"""Run a cumulative scan using the tests exported by Lean itself.

Python computes empirical results. PrefixSieve.lean proves both identities
implemented below. Independent direct checks use the original Lean counts.
A test of every interval on a finite grid is never a limiting estimate.
"""
from __future__ import annotations
import argparse
from hashlib import sha256
import json
from math import isqrt
from pathlib import Path
import numpy as np

from fact_data import atomic_file
import sieve_mine as mine

CAT = mine.ROOT / 'sieves-pressure.toml'

def primes_to(n):
    prime=np.ones(n+1,dtype=bool)
    prime[:2]=False
    for q in range(2,isqrt(n)+1):
        if prime[q]:
            prime[q*q::q]=False
    return prime

def difference(events,starts,shift):
    totals=np.cumsum(events,dtype=np.int64)
    return totals[2*starts+shift]-totals[starts+shift]

def contents(limit,y,prime):
    """Events indexed by p. Here trial primality is a check on the outcome."""
    viable=prime.copy()
    viable[:y+1]=False
    for q in range(max(2,y+1),isqrt(limit)+1):
        if prime[q]:
            viable[q*q::q] |= prime[q:limit//q+1]
    return prime[:-2] & viable[2:], prime[:-2] & prime[2:]

def counts(limit,y,prime,left,right):
    # Each (q,r) contributes once, even if another q produces the same product.
    events=np.zeros(limit+1,dtype=np.int64)
    for q in range(max(2,y+1),isqrt(limit)+1):
        if prime[q]:
            events[q*q::q] += left[q*q-2:limit-1:q] & right[q:limit//q+1]
    return events

def digest(*arrays):
    h=sha256()
    for a in arrays:
        h.update(np.ascontiguousarray(a,dtype='<i8').tobytes())
    return h.hexdigest()

def scan(methods,first,last,y=1,*,masks=None,verify=()):
    mine.validate(methods)
    if any(type(v) is not int for v in (first,last,y)) or not (3<=first<=last and 0<=y<=first+2):
        raise ValueError('Require 3 <= first <= last and 0 <= y <= first+2')
    if any(m.kind not in mine.SCREENS for m in methods):
        raise ValueError('Use sieve_mine.evaluate for opaque column and interval methods')
    starts=np.arange(first,last+1,dtype=np.int64)
    limit=2*last+2
    prime=primes_to(limit)
    a,b=contents(limit,y,prime)
    pool,truth=difference(a,starts,0),difference(b,starts,0)
    if not np.all(pool>=truth):
        raise ArithmeticError('Tried to remove a genuine pair')
    if masks is None:
        masks=mine.screen_masks(methods,limit)
    if len(masks)!=len(methods):
        raise ValueError('Missing a screen')
    left,right=np.ones(limit+1,dtype=bool),np.ones(limit+1,dtype=bool)
    stages=[]
    old=None
    for m,raw in zip(methods,masks,strict=True):
        vec=np.frombuffer(raw,dtype=np.uint8)
        if len(vec)!=limit+1 or vec.max()>1 or not np.all(vec[4:][prime[4:]]):
            raise ValueError('Invalid mask or rejected prime for '+m.name)
        if m.side!='right':
            left &= vec.astype(bool)
        if m.side!='left':
            right[4:] &= vec[4:].astype(bool)
        events=counts(limit,y,prime,left,right)
        # The q*r range is X+2 < q*r <= 2X+2.
        up=difference(events,starts,2)
        floor=np.maximum(pool-up,0)
        gap=truth+up-pool
        if np.any(gap<0) or (old is not None and np.any(old<up)):
            raise ArithmeticError('Invalid loss or failure of monotonicity')
        old=up
        bad=starts[floor==0]
        first_bad=int(bad[0]) if bad.size else None
        stages.append(dict(add=m.name,positive=int((floor>0).sum()),
            exact_upper=int((gap==0).sum()),first_zero=first_bad,
            max_overcount=int(gap.max()),max_location=int(starts[gap.argmax()]),
            counts_sha256=digest(up,floor)))
    checks=list(dict.fromkeys(verify))
    if any(type(x) is not int or x<first or x>last for x in checks):
        raise ValueError('Check points must be in the reported interval')
    if checks:
        for row in mine.evaluate(methods,checks,y):
            i=row['X']-first
            if (row['pool'],row['combined_upper'],row['twin_floor'])!=(pool[i],up[i],floor[i]):
                raise ArithmeticError(f'Disagreement with direct Lean evaluation at X={row["X"]}')
    report=dict(first=first,last=last,y=y,windows=len(starts),
        with_pairs=int((truth>0).sum()),pool_twins_sha256=digest(pool,truth),
        stages=stages,checks=checks)
    return report,(pool,truth,up,floor)

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--catalog',type=Path,default=CAT)
    p.add_argument('--first',type=int,default=3)
    p.add_argument('--last',type=int,default=100000)
    p.add_argument('--y',type=int,default=1)
    p.add_argument('--check-through',type=int,default=1000)
    p.add_argument('--out',type=Path,default=mine.ROOT/'.fact-cache/prefix.json')
    a=p.parse_args()
    report,_=scan(mine.load([a.catalog]),a.first,a.last,a.y,
                  verify=range(a.first,min(a.last,a.check_through)+1))
    for s in report['stages']:
        print(s['add'],s['positive'],s['exact_upper'],s['max_overcount'])
    atomic_file(a.out,(json.dumps(report,indent=2)+'\n').encode())
