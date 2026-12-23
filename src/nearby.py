"""Diagnose the missing shift-two bound without supplying primality labels.

All numerical decisions use integer arithmetic. The comparison at any finite
list of scales is an experiment, never evidence of a certified tail bound.
The optional prime sieve checks the completed counts independently.
"""
from __future__ import annotations
import argparse
from hashlib import sha256
import json
from math import isqrt
from pathlib import Path
from typing import NamedTuple

import numpy as np
from fact_data import DEFAULT_CACHE, atomic_file
from prefix_mine import primes_to
import sieve_mine

def cube_floor(n):
    if type(n) is not int or n<0:
        raise ValueError('Natural limit required')
    a,b=0,1<<(n.bit_length()//3+1)
    while b-a>1:
        x=(a+b)//2
        if x**3<=n:
            a=x
        else:
            b=x
    return a

def gates(top,b,bases=(2,3)):
    if not all(type(a) is int and a>=0 for a in (top,b,*bases)) or top<3:
        raise ValueError('Nonnegative inputs, top at least 3 required')
    if (b+1)**3<=top:
        raise ValueError('Trial cutoff does not cover this scale')
    ok=np.ones(top+1,dtype=bool)
    ok[:2]=False
    # Removing multiples starting at 2d preserves the divisor itself.
    for d in range(2,min(b,top//2)+1):
        ok[2*d::d]=False
    ok[np.arange(2,isqrt(top)+1,dtype=np.int64)**2]=False
    for m in np.flatnonzero(ok):
        n=int(m)
        for a in bases:
            if a%n and pow(a,n-1,n)!=1:
                ok[n]=False
                break
    return ok

def bitset(values):
    return int.from_bytes(np.packbits(values,bitorder='little'),'little')

def pairs(ones,j):
    return [(ones & (ones >> (2*i))).bit_count() for i in range(1,4*j+1)]

class Profile(NamedTuple):
    count:int
    gaps:list[int]
    @property
    def others(self):
        return sum(self.gaps[1:])
    @property
    def target(self):
        return self.gaps[0]
    def fits(self,j,c,d):
        if any(type(n) is not int or n<0 for n in (j,c,d)) or len(self.gaps)!=4*j or j<1:
            raise ValueError('Invalid comparison')
        return self.others<=(4*j-1)*c*j**d*self.target

def profile(ok,j):
    n=2**j
    if len(ok)<n+1:
        raise ValueError('Screen shorter than the interval')
    start=n//(8*j)
    # The sliced view contains only odd entries. In this view a gap
    # of 2i in the original coordinates is a shift by i bits.
    block=ok[start+1+(start%2):n+1:2]
    bits=bitset(block)
    return Profile(bits.bit_count(),[(bits & (bits>>i)).bit_count() for i in range(1,4*j+1)])

def inspect(j,c=2,d=0,*,audit=True,direct=False):
    if type(j) is not int or j<16:
        raise ValueError('Near.total_mass needs j >= 16')
    n=2**j
    b=cube_floor(n)
    start=n//(8*j)
    ok=gates(n,b)
    report=profile(ok,j)
    if n>8*j*sum(report.gaps) or 3*n>8*j*report.count:
        raise ArithmeticError('Mass inequality failed')
    denom=(4*j-1)*report.target
    result=dict(j=j,N=n,start=start,b=b,screen_count=report.count,
        sha256=sha256(ok.tobytes()).hexdigest(),
        hits=report.gaps,nearby=report.others,step_two=report.target,
        min_integer_factor=(report.others+denom-1)//denom if denom else None,
        comparison=dict(c=c,d=d,holds=report.fits(j,c,d)))
    if direct:
        entry=sieve_mine.Item('Two bases','ShiftTransfer.cheap','NeighborRun',
                              'ShiftTransfer.both','screen',[b])
        [mask]=sieve_mine.screen_masks([entry],n)
        if mask!=ok.tobytes():
            raise ArithmeticError('Disagreement with the Lean screen')
        result['screen_checked_against_lean']=True
    if audit:
        prime=primes_to(n)
        if (prime & ~ok).any():
            raise ArithmeticError('Rejected a prime')
        truth=profile(prime,j)
        bad=int(np.count_nonzero(ok[start+1:] & ~prime[start+1:]))
        loss=[x-y for x,y in zip(report.gaps,truth.gaps,strict=True)]
        if min(loss)<0 or max(loss)>2*bad:
            raise ArithmeticError('Shift transfer discrepancy')
        result['audit']=dict(actual_twins=truth.target,false_survivors=bad,
                             overcount_at_two=loss[0],max_overcount=max(loss))
    return result

def study(a=16,b=24,*,c=2,d=0,lean=(),audit=True,progress=None):
    if not 16<=a<=b or any(j<a or j>b for j in lean):
        raise ValueError('Invalid scale range for nearby shifts')
    out=[]
    for j in range(a,b+1):
        item=inspect(j,c,d,direct=j in lean,audit=audit)
        if progress:
            progress(item)
        out.append(item)
    return out

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--first',type=int,default=16)
    p.add_argument('--last',type=int,default=24)
    p.add_argument('--lean',type=int,nargs='*',default=[])
    p.add_argument('--c',type=int,default=2)
    p.add_argument('--d',type=int,default=0)
    p.add_argument('--unlabeled',action='store_true')
    p.add_argument('--out',type=Path,default=DEFAULT_CACHE/'nearby.json')
    a=p.parse_args()
    def display(x):
        print(x['j'],x['step_two'],x['nearby'],x['min_integer_factor'],
              x.get('audit',{}).get('overcount_at_two','-'),flush=True)
    records=study(a.first,a.last,c=a.c,d=a.d,lean=a.lean,
                  audit=not a.unlabeled,progress=display)
    atomic_file(a.out,(json.dumps(records,indent=2)+'\n').encode())
