"""Certified reciprocal integral over a four- to six-factor box cut by sum=1."""
from math import factorial as fac, comb, prod
from functools import cache
from collections import Counter
from itertools import product
from patterns import gen, shape, loss, name
W=10**20
D=100000
@cache
def polynomial(e,a):
 m=2*a+e
 r=1
 while m**r<e**r*10**14:r+=1
 weight=[e**i*m**(r-1-i) for i in range(r)]
 poly=[fac(j)*(-2)**j*sum(comb(i,j)*weight[i] for i in range(j,r)) for j in range(r)]
 return poly,m**r+e**r,m**r-e**r

@cache
def cone(l):
 e=D-sum(l)
 n=len(l)
 if e<=0:return 0,0
 f=[1];lo=hi=1
 for a in l:
  p,bl,bh=polynomial(e,a)
  lo*=bl;hi*=bh
  g=[0]*(len(f)+len(p)-1)
  for i,v in enumerate(f):
   for j,w in enumerate(p):g[i+j]+=v*w
  f=g
 x=f[0]
 for k,v in enumerate(f[1:],1):
  x=x*(k+n-1)+v
 z=x*e**(n-1)*D*2**n*W
 q=fac(n-2+len(f))
 return z//(q*lo),-(-z//(q*hi))

@cache
def slab(tup,bs):
 a=b=0
 if sum(bs[j+1] for j in tup)<=D or sum(bs[j] for j in tup)>=D:return 0,0
 counts=Counter(tup)
 for up in product(*(range(c+1) for c in counts.values())):
  l=[];m=1
  for j,(s,c) in zip(up,counts.items()):
   l.extend([bs[s]]*(c-j)+[bs[s+1]]*j)
   m*=comb(c,j)
  low,high=cone(tuple(l))
  if sum(up)%2: low,high=-high,-low
  a+=m*low;b+=m*high
 f=prod(fac(c) for c in counts.values())
 assert b>=0
 return max(0,a//f),-(-b//f)
def integral(b=shape,fn=loss,pr=False):
 bounds=b
 a=c=0
 for idx in gen(b):
  w=fn(idx)
  if not w: continue
  l,r=slab(idx,bounds)
  a+=l*w;c+=r*w
  if pr:print(name(idx),w,l/W,r/W,flush=True)
 if pr:print(a/W,c/W,'width',(c-a)/W, 'count',cone.cache_info(),flush=True)
 return a,c
if __name__=='__main__':
 integral(pr=True)
