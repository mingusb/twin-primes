"""Tighter fourth-prefix savings with a positive tail and projective Jensen bounds."""
from fractions import Fraction as F
from math import prod
from qfour import weighted,gn,endpoint,split

from hybrid import bs
from slots import Jensen
from poly import V,initial,partition,q3,union,det,triang


def regions(k=7):
    t,u,v,w,r,one=gn.t,gn.u,gn.v,gn.w,gn.r,gn.one
    h,ell=gn.h,gn.ell
    pts=([one]+[V((*([21]*n),*([0]*(5-n)),100)) for n in (1,2,3)]
         +[V((21,21,21,21,21*q,100)) for q in (1,k)])
    P=initial(pts,[21*one-100*t,t-u,u-v,v-w,r-w,k*w-r])
    P,_=partition(P,[500*w-one,ell-h-2*v,one-t-4*u])
    parts,_=union([P],[gn.improved(i) for i in (1,6,2,3,5)])
    _,parts=union(parts,q3(t,u,v,ell,one))
    parts,_=union(parts,q3(t,u,v,h+2*v,one))
    return weighted(parts,t,u,v,one)


def tangent(n=8,k=7):
    # Slope and value at the midpoint of each strip, enclosed from U.
    # J(x)>=integral of y U(y-1)/(y-1)^2 from x to 9.
    m=512
    assert m%(2*n)==0
    values=bs.tables(2**15,8,m)
    lower=[0]*(9*m+1)
    for i in range(9*m,5*m,-1):
        lower[i-1]=lower[i]+i*values[i-m][0]//(i-m)**2
    out={3*n:(gn.unit,0)}
    for i in range(3*n+1,5*n+1):
        out[i]=gn.tangent(F(i-1,n),F(i,n))
    for i in range(5*n+1,k*n+1):
        j=(2*i-1)*m//(2*n)
        lo,hi=values[j-m]
        # At the midpoint, J >= lower[j]/bs.W. Decrease intercept and increase slope.
        A=(F(lower[j],bs.W)+F(j*j*lo,(j-m)**2*bs.W))*gn.unit
        B=F(j*m*hi,(j-m)**2*bs.W)*gn.unit
        x,y=A.__floor__(),B.__ceil__()
        assert x>=0 and y>=0
        if x*n<i*y:
            x,y=(gn.unit*lower[i*m//n])//bs.W,0
        out[i]=(x,y)
    return out


def balanced(T,d,a,b):
    if not b:return a*Jensen(T,d)
    scale=2**25*max(p[-1] for p in T)
    weights=[scale//p[-1] for p in T]
    for i in range(2):
        sums=[sum(p[c]*wt for p,wt in zip(T,weights)) for c in (0,1,2,3,4,4)]
        M=prod(sums)
        coeff=[M//s for s in sums[:5]]
        coeff[-1]*=2
        weights=[max(1,M//sum(x*y for x,y in zip(coeff,p))) for p in T]
    z=[p*wt for p,wt in zip(T,weights)]
    m=[a*p[3]-b*p[4] for p in z]
    M=sum(m)
    assert min(m)>=0 and M>0
    vals=[sum(p[j]*(M+k) for p,k in zip(z,m)) for j in range(5)]
    return gn.scale*2*d*prod(weights)*M*(7*M)**7//(120*6*prod(vals)*vals[3]*vals[4])


def fourth(n=8,k=7):
    parts=regions(k)
    print('Fourth pieces',len(parts),flush=True)
    coeffs=tangent(n,k)
    total=counts=0
    for i in range(3*n,k*n+1):
        a,b=coeffs[i]
        assert a*n>=b*i
        todo=[]
        for m,P in parts:
            inside,rest=split(P,i*gn.w-n*gn.r)
            if rest:todo.append((m,rest))
            if inside:
                for T in triang(inside):
                    d=det(T)
                    if not d:continue
                    val=balanced(T,d,a,b)
                    total+=m*val
                    counts+=1
        parts=todo
        if i%n==0:
            print('rank 4 through',i//n,'simplices',counts,'>=',endpoint(F(total,2*gn.unit*gn.scale)),flush=True)
    assert not parts
    return F(total,2*gn.unit*gn.scale)


if __name__=='__main__':
    if not __debug__:raise RuntimeError('Enable assertions')
    print('Improved fourth gain >=',endpoint(fourth()))
