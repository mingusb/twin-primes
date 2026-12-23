#!/usr/bin/env python3
"""Reproduce RegionData.lean by rational pulling triangulation.
Run python3 sieve154/regions.py to check the committed module or pass
--emit to print that module. No binary floating point is used.
"""
import sys
from pathlib import Path
from fractions import Fraction as F
from itertools import combinations
from functools import lru_cache
import math
def det(mm):
    if not mm: return F(1)
    n=len(mm)
    if n==1:return mm[0][0]
    return sum((-1)**i*a*det([r[:i]+r[i+1:] for r in mm[1:]]) for i,a in enumerate(mm[0]) if a)
def walls(k):
    # in coordinates r,s,t,d,y, with z=1-r-s-t-d-y
    ret=[(-42,504,0,0,0,0),(0,-1,1,0,0,0),(0,0,-1,1,0,0),
        (70,0,0,-504,0,0),(-70,0,0,0,504,0),(144,0,0,0,-504,0),
        (204,0,0,-504,-504,0),(-315,1008,504,504,504,0),
        (360,-504,-504,-504,-504,-504),(-336,504,504,504,504,504)]
    if k==3:ret+=[(-70,0,0,0,0,504),(0,0,0,0,1,-1)]
    else:ret+=[(0,0,-1,0,0,1),(0,0,0,1,0,-1)]
    return ret
def dot(h,v):return h[0]+sum(a*b for a,b in zip(h[1:],v,strict=True))
def cell(hs):
    pts=set()
    n=len(hs[0])-1
    for hh in combinations(hs,n):
        m=[h[1:] for h in hh]
        d=det(m)
        if not d:continue
        z=tuple(F(det([h[1:i+1]+(-h[0],)+h[i+2:] for h in hh]),d) for i in range(n))
        if all(dot(h,z)>=0 for h in hs):pts.add(z)
    vs=sorted(pts)
    faces=[frozenset(i for i,v in enumerate(vs) if dot(h,v)==0) for h in hs]
    @lru_cache(None)
    def hull(face,dim):
        i=min(face)
        if dim==0:
            assert len(face)==1
            return [(i,)]
        subs={f&face for f in faces if i not in f and len(f&face)>=dim}
        return [(i,)+q for t in sorted((s for s in subs if not any(s<r for r in subs)),key=sorted) for q in hull(t,dim-1)]
    inds=hull(frozenset(range(len(vs))),n)
    return vs,inds
def triwalls(a,b,k,lim=615255):
    # coordinates D, central w, left t / left u
    ret=[(-lim,1000000,0,0),(5,-8,0,0),(2,-5,3,0),(1,-1,-1,0)]
    if k==1:ret+=[(-a,0,0,36),(1,0,-2,-1)]
    else:ret+=[(-b,0,0,21),(-2,5,0,-3)]
    return ret

def price(points):
    n=len(points)-1
    volume=abs(det([v+(1,) for v in points]))/math.factorial(n)
    assert volume>0
    m=[sum(row)/(n+1) for row in zip(*points,strict=True)]
    if n==3:
        D,w,z=m
        return 2*volume/(D**2*w*z*(1-w-z))
    return F(16,5)*volume/(math.prod(m)*(1-sum(m)))

def generate(key,fn,hs):
    vs,inds=cell(hs)
    denom=math.lcm(*(v.denominator for w in vs for v in w))
    masks=[sum((dot(h,v)==0)<<i for i,h in enumerate(hs)) for v in vs]
    def path(seq):
        a=2**len(hs)-1
        key=[]
        for v in seq[::-1]:
            a&=masks[v]
            key.append(a)
        return tuple(key[::-1][1:])
    inds.sort(key=path)
    assert len({path(i) for i in inds})==len(inds)
    val=sum(math.floor(price([vs[i] for i in seq])*10**14) for seq in inds)
    lines=[]
    for v in vs:
        xyz=[int(t*denom) for t in v]+[0]*(5-len(v))
        lines.append('⟨'+','.join(str(t) for t in xyz)+'⟩')
    cells=['['+','.join(map(str,seq))+']' for seq in inds]
    def stack(rows,step):
        return ',\n  '.join(','.join(rows[i:i+step]) for i in range(0,len(rows),step))
    return f"""
def {key}Pts : List Point := [
  {stack(lines,2)}]

def {key}Fan : List Cell := [
  {stack(cells,4)}]

theorem {key}_shape :
    shape {denom} ({fn}) {key}Pts {key}Fan = true := by decide +kernel

def {key} := amount {denom} {key}Pts {key}Fan

theorem {key}_cost : {key} = {val} := by decide +kernel
""",val

def draft():
    s="""import RegionCheck

/-! Exact input to the simplex checks. Source: sieve154/regions.py.
The generator supplies only the vertices, incidences and claimed
totals. The kernel recomputes all the arithmetic. -/
namespace PrimeWindows.Regions

set_option maxRecDepth 8192
set_option maxHeartbeats 16000000
"""
    j=g=0
    for name,a,b in [('first',3,7),('second',5,6)]:
        for k,tag in [(1,'Middle'),(2,'Last')]:
            q,z=generate(name+tag,'triple %s %s %s'%(a,b,str(k==1).lower()),triwalls(a,b,k))
            j+=z
            s+=q
    for i,name in [(3,'threeSmall'),(4,'fourSmall')]:
        q,z=generate(name,'six '+str(i==3).lower(),walls(i))
        g+=z
        s+=q
    s+=f"""
def layer := firstMiddle + firstLast + secondMiddle + secondLast
def removed := threeSmall + fourSmall

theorem layer_sum : layer = {j} := by
  rw [layer,firstMiddle_cost,firstLast_cost,secondMiddle_cost,secondLast_cost]

theorem removed_sum : removed = {g} := by
  rw [removed,threeSmall_cost,fourSmall_cost]

#print axioms layer_sum
#print axioms removed_sum
#print axioms threeSmall_shape
#print axioms fourSmall_shape

end PrimeWindows.Regions
"""
    return s
if __name__=='__main__':
    data=draft()
    if sys.argv[1:]==['--emit']:
        print(data,end='')
    else:
        target=Path(__file__).resolve().parents[1]/'RegionData.lean'
        if data!=target.read_text():
            raise SystemExit('RegionData.lean differs')
        print('RegionData.lean reproduced exactly')
