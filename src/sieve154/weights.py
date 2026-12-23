"""Finite evaluation of Song–Yue's 98-component weight on physical translates.

This is a long-double experiment, not an asymptotic bound. No residues are
sampled. For 10^7 <= x <= 4*10^7, W0=1. All used lengths at nontrivial
roots exceed .007. Outside this range the fast mask needs a separate proof.
"""
from collections import Counter
from functools import lru_cache
from itertools import combinations
from math import prod, factorial, log
from pathlib import Path
import sys
import numpy as np
from tables import controls, matrices, read, DEN
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from gap156 import H34

R = np.longdouble
Y, cap = R(".2866"), R(".14825")
kn, delta = R(".0599995"), R(".0021581")

@lru_cache(None)
def partitions(n):
    if n==0:
        return ((),)
    out=[]
    for q in partitions(n-1):
        out.append(q+((n-1,),))
        for k in range(len(q)):
            out.append(q[:k]+(q[k]+(n-1,),)+q[k+1:])
    return tuple(out)

def group(t,index):
    return tuple(tuple(t[i] for i in g) for g in index)

def distinct(keys,moment):
    # Möbius inversion of the partition lattice enforces distinct sites.
    total=0
    for p in partitions(len(keys)):
        total+=prod((-1)**(len(g)-1)*factorial(len(g)-1)*moment(tuple(sorted(g)))
                    for g in group(keys,p))
    return total

def failed(s,ts):
    # SY 3.971–3.974. The empty site retains the entire length.
    # Since min(ts)>.007 it is the worst deletion on the low range.
    assert min(ts)>R('.007')
    if s<=R('.2133'):
        return False
    inner=s<=R('.2628609')
    b,c,e= (179800,252920,325858) if inner else (200000,272938,346058)
    if s*10**6+10500>(239258 if inner else 262938):
        return True
    for j in range(28):
        a=7000+1500*j
        next_y=a+1500
        B=max(b,min(c-3*next_y//2,e-3*next_y))//500
        M=sum(int(np.ceil(t*2000)) for t in ts if 10**6*t>=a)
        if M>B:
            return True
    return False

def frame(text,x,matrix_reader=matrices):
    if not 10**7<=x<=4*10**7:
        raise ValueError("Only the documented small-x mask regime is implemented")
    assert log(log(log(x)))<2
    lnx=np.log(R(x))
    c,v,u,pr,gm,ls=controls(text)
    c,v,u=(np.array(a,dtype=R)/10**15 for a in [c,v,u])
    mat=np.array(matrix_reader(text)[0],dtype=R)/DEN
    # primes up to x^a are among 2,3,5,7,11,13 for all supported x.
    primes=[p for p in [2,3,5,7,11,13] if p**4000 <= x**593]
    period=prod(primes)
    grid=np.arange(period)[:,None]+np.array(H34)[None,:]
    @lru_cache(None)
    def tl(r):
        return np.log(R(r))/lnx
    @lru_cache(None)
    def profile(r):
        t=tl(r)
        z=(t-R('.01'))/(t+R('.01'))
        g=R('23.680632001327476')*np.exp(-R('12.950966720631120')*t/2)
        g*=R('.982')/(1+164*t/Y)+R('.018')/(1+R('.1')*t/Y)
        return g*(c@np.array([1,z,(3*z*z-1)/2,(5*z**3-3*z)/2],dtype=R))
    def knot(a,s):
        k=(s-kn)/delta
        if k<0 or k>len(a[0])-1:
            return 0*a[:,0]
        i=min(int(k),len(a[0])-2)
        return a[:,i]+(k-i)*(a[:,i+1]-a[:,i])
    squarefree=[q for m in range(len(primes)+1) for q in combinations(primes,m)]
    @lru_cache(None)
    def monomial(q):
        g=np.ones_like(grid,dtype=np.int64)
        for p in q:
            g*=1-p*(grid%p==0)
        return g.sum(axis=1).astype(R)/prod(p-1 for p in q)
    @lru_cache(None)
    def assign(blocks):
        return distinct(blocks,lambda gs:monomial(tuple(sorted(p for g in gs for p in g))))
    d=np.zeros((period,4),dtype=R)
    active=discard=0
    for q in squarefree[1:]:
        s=tl(prod(q))
        if s<kn or s>Y:
            continue
        drop=failed(s,[tl(p) for p in q])
        active+=1
        discard+=int(drop)
        av,au=knot(v,s),knot(u,s)
        for indices in partitions(len(q)):
            blocks=group(q,indices)
            vec=profile(1)**(34-len(blocks))
            for block in blocks:
                vec=vec*profile(prod(block))
            vv,uu=av@vec,au@vec
            coef=np.array((vv,vv-uu,vv*drop,(vv-uu)*drop),dtype=R)
            d+=assign(blocks)[:,None]*coef[None,:]
    d/=lnx**34
    probes=[]
    for a,b in pr:
        t=R(a)/1000
        z=np.full(grid.shape,-R(b)/10**12,dtype=R)
        for q in squarefree:
            r=prod(q)
            if tl(r)<t:
                z+=(-1)**len(q)*(t-tl(r))*(grid%r==0)
        probes.append(z/(R('.4')*t))
    @lru_cache(None)
    def moment(ks):
        return prod(probes[k] for k in ks).sum(axis=1)
    bf=np.empty((period,48),dtype=R)
    for j,(ks,e) in enumerate(ls):
        bf[:,j]=distinct(ks,moment)*(R(10**15)/gm[len(ks)]/2**e)
    assert np.all(bf[:,0]==1)
    z=np.hstack([bf*d[:,0:1],bf*d[:,1:2],d[:,2:]])
    w=((z@mat)*z).sum(axis=1)
    yy=(d[:,0]-d[:,2])**2
    zz=(d[:,1]-d[:,3])**2
    assert np.all(w>=0) and np.all(w>=yy-zz)
    return w,yy,zz,dict(period=period,primes=primes,nonzero_grid_roots=active,
                         roots_in_mask=discard,components=z.shape[1],
                         coordinates=34,list_probes=bf.shape[1])

if __name__=='__main__':
    w,y,z,summary=frame(read(sys.argv[1]),int(sys.argv[2]))
    print(summary)
    print('range',w.min(),w.max(),'signed',np.min(y-z),np.max(y-z))
