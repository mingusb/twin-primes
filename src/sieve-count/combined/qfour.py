"""Independent fourth-prefix improvements for the eight prime sieve terms."""
from fractions import Fraction as F
from math import prod,factorial
from hybrid import gn
from poly import V,basis,initial,partition,split,union,triang,det,q3
from certify import table,endpoint,K,A,B,MU,old_table
from slots import Jensen


def high(t,a,one):
    return a.denominator*t-a.numerator*one


def weights(t,u,v,one):
    return [
        (5,[-high(t,A,one)]),
        (4,[high(t,A,one),-high(t,B,one),-high(u,A,one)]),
        (3,[high(t,A,one),-high(t,B,one),high(u,A,one),-high(v,A,one)]),
        (2,[high(t,A,one),-high(t,B,one),high(u,A,one),high(v,A,one)]),
        (3,[high(t,B,one),-high(u,A,one)]),
        (2,[high(t,B,one),high(u,A,one),-high(u,B,one),-high(v,A,one)]),
        (1,[high(t,B,one),high(u,A,one),-high(u,B,one),high(v,A,one)]),
        (1,[high(t,B,one),high(u,B,one),-high(v,A,one)]),
    ]


def weighted(parts,t,u,v,one):
    out=[]
    for P in parts:
        for factor,tests in weights(t,u,v,one):
            p,_=partition(P,tests)
            if p:out.append((factor,p))
    return out


def regions():
    t,u,v,w,r,one=gn.t,gn.u,gn.v,gn.w,gn.r,gn.one
    h,ell=gn.h,gn.ell
    pts=([one]+[V((*([21]*n),*([0]*(5-n)),100)) for n in (1,2,3)]
         +[V((21,21,21,21,21*q,100)) for q in (1,5)])
    P=initial(pts,[21*one-100*t,t-u,u-v,v-w,r-w,5*w-r])
    P,_=partition(P,[500*w-one,ell-h-2*v,one-t-4*u])
    parts,_=union([P],[gn.improved(i) for i in (1,6,2,3,5)])
    _,parts=union(parts,q3(t,u,v,ell,one))
    parts,_=union(parts,q3(t,u,v,h+2*v,one))
    return weighted(parts,t,u,v,one)


def fourth(n=4):
    parts=regions()
    print('Fourth pieces',len(parts),flush=True)
    total=counts=0
    for i in range(3*n,5*n+1):
        a,b=gn.tangent(F(i-1,n),F(i,n))
        todo=[]
        for m,P in parts:
            inside,rest=split(P,i*gn.w-n*gn.r)
            if rest:todo.append((m,rest))
            if inside:
                for T in triang(inside):
                    d=det(T)
                    if not d:continue
                    val=gn.unit*Jensen(T,d) if i==3*n else gn.weighted_jensen(T,d,a,b)
                    total+=m*val
                    counts+=1
        parts=todo
        if i%n==0:
            print('rank 4 through',i//n,'simplices',counts,'>=',endpoint(F(total,2*gn.unit*gn.scale)),flush=True)
    assert not parts
    return F(total,2*gn.unit*gn.scale)


def twofold_regions():
    t,u,v,w,one=basis(4)
    h=t+u+v
    pts=[V((*([21]*i),*([0]*(4-i)),100)) for i in range(5)]
    P=initial(pts,[21*one-100*t,t-u,u-v,v-w,w])
    P,_=partition(P,[500*w-one,one-t-4*u])
    parts,_=union([P],q3(t,u,v,h+2*v,one))
    return weighted(parts,t,u,v,one)


def bound_simplex(T,d):
    # In four dimensions the five affine denominators are t,u,v,w,L-h-w.
    mat=[list(p[:4])+[5*p[4]-8*sum(p[:4])] for p in T]
    assert all(min(row)>0 for row in mat)
    M=2**30*max(p[4] for p in T)
    weights=[M//p[4] for p in T]
    for k in range(3):
        sums=[sum(a*b for a,b in zip(weights,col)) for col in zip(*mat)]
        m=prod(sums)
        if k==2:break
        coeff=[m//v for v in sums]
        weights=[max(1,m//sum(c*z for c,z in zip(coeff,row))) for row in mat]
    return gn.scale*8*5**5*d*prod(weights)//(24*m)


def twofold(rows):
    t,u,v,w,one=basis(4)
    parts=twofold_regions()
    print('Twofold pieces',len(parts),flush=True)
    acc=F(0)
    counts=0
    for s,h in rows:
        cut=8*s.denominator*(t+u+v+w)+8*s.numerator*w-5*s.denominator*one
        todo=[]
        subtotal=0
        for factor,P in parts:
            inside,rest=split(P,cut)
            if rest:todo.append((factor,rest))
            if inside:
                for T in triang(inside):
                    d=det(T)
                    if d:
                        subtotal+=factor*bound_simplex(T,d)
                        counts+=1
        parts=todo
        acc+=h*F(subtotal,gn.scale)
    print('twofold count',counts,'lower',endpoint(acc),flush=True)
    return acc


if __name__=='__main__':
    if not __debug__:raise RuntimeError('Enable assertions')
    g=fourth()
    bonus=twofold(table(2*K))
    print('Combined >=',endpoint(g+bonus),flush=True)
