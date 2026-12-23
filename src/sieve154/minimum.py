"""Compare the two ordinary weights, their pointwise minimum and the least
majorant for a fixed signed prime expression. Includes all starts in each band.
Recomputes the actual net charge after applying the chosen majorant.
"""
import json, sys, math
from pathlib import Path
import numpy as np
from weights import frame,R,H34
from tables import read,SHA
from patch import patch

def empirical(x,period,primes):
    # Each row in the period collects ordinary, endpoint, empty and signed-hit mass.
    sums=np.zeros((period,4),dtype=R)
    endpoints=0
    # Check each block by counting prime hits at the 34 sites, and independently
    # test consecutiveness of endpoint hits using a prefix sum over all numbers.
    for lo in range(x+1,2*x+1,512000):
        hi=min(lo+512000,2*x+1)
        n=np.arange(lo,hi)
        hit=sum(primes[lo+i:hi+i] for i in H34)
        ps=np.r_[0,primes[lo:hi+156].cumsum(dtype=int)]
        rights=(ps[156:-1]-ps[1:-156])==0
        ends=(primes[lo:hi]&primes[lo+156:hi+156]&rights).astype(bool)
        assert np.all(hit[ends]==2)
        endpoints+=int(ends.sum())
        u=(2*n-3*x)/(R('.98')*x)
        mask=abs(u)<1
        m=n[mask]%period
        g=np.exp(-1/(1-u[mask]**2))
        isend=ends[mask]
        np.add.at(sums[:,0],m,g)
        np.add.at(sums[:,1],m,g*isend)
        np.add.at(sums[:,2],m,g*(hit[mask]==0))
        np.add.at(sums[:,3],m,g*hit[mask])
    return sums.T,endpoints

def compare(t,x,primes,ref,cache=None):
    w,y,z,_=frame(t,x)
    v,a,b,_=frame(t,x,patch)
    assert np.array_equal(y,a) and np.array_equal(z,b)
    g=y-z
    c=np.minimum(w,v)
    r=np.maximum(0,g)
    q,num=empirical(x,len(w),primes)
    if cache: np.savez(cache/f'{x}.npz',q=q,num=num)
    total,ends,blank,hits=q
    ordinary=total-blank-ends
    assert min(ordinary)>=-1e-8
    den=total@w
    assert ref['consecutive_156']==num
    assert abs(ends@w*1e6/den-ref['actual_cost'])<1e-6
    def parts(j):
        overall=total@j
        pay=ends@(2*g-j)
        rebate=blank@j
        price=overall+pay-rebate
        assert abs(price-(2*ends@g+ordinary@j))<=1e-12*den
        return {k:float(1e6*s/den) for k,s in zip(
            ('total','endpoints','empty','net'),(overall,pay,rebate,price),strict=True)}
    out=dict(x=x,consecutive_156=num,prime_score=float(hits@g*1e6/den),
             original=parts(w),altered=parts(v),minimum=parts(c),floor=parts(r))
    assert out['floor']['net']<=out['minimum']['net']+1e-6
    for a in ['original','altered']:assert out['minimum']['net']<=out[a]['net']+1e-6
    return out

def main():
    if not __debug__: raise RuntimeError("Run with assertions enabled")
    t=read(sys.argv[1])
    path=Path(sys.argv[2]) if len(sys.argv)>2 else None
    if path:path.mkdir(exist_ok=True,parents=True)
    indata=Path(__file__).resolve().parents[1]/'evidence'/'gap_joint.json'
    refs=json.loads(indata.read_text())['bands']
    primes=np.ones(80000157,dtype=np.uint8)
    primes[:2]=0
    for i in range(2,math.isqrt(len(primes))+1):
        if primes[i]: primes[i*i::i]=0
    report=dict(sha256=SHA,scope="finite, floating-point, all translates. Signed weights in ppm of the original total.",
            bands=[compare(t,x,primes,ref,path) for x,ref in zip([10**7,2*10**7,4*10**7],refs,strict=True)])
    print(json.dumps(report,indent=2))
if __name__=='__main__':main()
