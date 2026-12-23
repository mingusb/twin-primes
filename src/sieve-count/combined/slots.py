"""A fourth-prefix gain with a known exponent in the switched product."""
from fractions import Fraction as F
from math import prod
from hybrid import gn,split,det,triang,endpoint
from gain import t,u,v,w,r,one,h,ell,V,initial,partition,q3,union,improved


def uncovered(k=3):
    points = ([one] + [V((*([1]*n), *([0]*(5-n)), 5)) for n in (1,2,3)]
              + [V((1,1,1,1,i,5)) for i in (1,k)])
    P = initial(points,[one-5*t,t-u,u-v,v-w,r-w,k*w-r])
    P,_ = partition(P,[500*w-one,ell-h-2*v,5*one-8*ell])
    _,ps=union([P],q3(t,u,v,ell,one))
    ps,_=union(ps,q3(t,u,v,h+2*v,one))
    _,ps=union(ps,[improved(i) for i in (1,6,2,3,5)])
    return ps


def Jensen(T,d):
    # Arbitrary positive homogeneous vertex scalings. Three rounds of balancing.
    factor=2**25*max(p[-1] for p in T)
    weights=[factor//p[-1] for p in T]
    for step in range(3):
        sums=[sum(p[i]*a for p,a in zip(T,weights)) for i in (0,1,2,3,4,4)]
        M=prod(sums)
        if step==2:break
        numbers=[M//s for s in sums[:5]]
        numbers[-1]*=2
        weights=[max(1,M//sum(c*v for c,v in zip(numbers,p))) for p in T]
    return gn.scale*2*6**6*d*prod(weights)//(120*M)


def gates(low,high,mask,scale=1000):
    # Guaranteed exponent d(n+S) when n ranges over [low,high]/scale.
    S=V((0,)*6)
    rem=[]
    for j,x in enumerate((t,u,v,w)):
        if (mask>>j)&1:S+=x
        else:rem.append(x)
    def test(z):
        return [(2*scale+3*low)*one + 3*scale*S-5*scale*z,
                (scale-high)*one -scale*(S+z)]
    out=test(ell)
    partial=S
    for x in rem:
        out+=test(partial+2*x)
        partial+=x
    return out


def assign(low,high,mask,scale=1000):
    # Reserve exactly S for q3. Split other prescribed primes between q1,q2
    # if a single assignment works throughout the interval in n.
    S=V((0,)*6)
    rem=[]
    for j,x in enumerate((t,u,v,w)):
        if (mask>>j)&1:S+=x
        else:rem.append(x)
    def test(z):
        return [(2*scale+3*low)*one + 3*scale*S-5*scale*z,
                (scale-high)*one -scale*(S+z)]
    groups=[]
    for subset in range((1<<len(rem))-1,-1,-1):
        a=V((0,)*6)
        b=a
        for j,x in enumerate(rem):
            if (subset>>j)&1:a+=x
            else:b+=x
        # d(n+S) >= n+S+b, n variable.
        groups.append([low*one-scale*a, (2*scale-2*high)*one - scale*(2*S+5*b),
                       (scale-2*high)*one-scale*(2*S+b)])
    return test(ell),groups


def center(low,high,mask,scale=1000):
    S=V((0,)*6)
    rem=[]
    for j,x in enumerate((t,u,v,w)):
        if (mask>>j)&1:S+=x
        else:rem.append(x)
    groups=[]
    for subset in range((1<<len(rem))-1,-1,-1):
        a=V((0,)*6); b=a
        for j,x in enumerate(rem):
            if (subset>>j)&1:a+=x
            else:b+=x
        groups.append([low*one-scale*a,
                       (scale-2*high)*one-scale*(S+2*b),
                       (2*scale-2*high)*one-scale*(5*S+2*b)])
    return [one+S-2*ell,2*one-3*S-2*ell],groups


def first(low,high,mask,scale=1000):
    S=V((0,)*6)
    rem=[]
    for j,x in enumerate((t,u,v,w)):
        if (mask>>j)&1:S+=x
        else:rem.append(x)
    groups=[]
    for subset in range((1<<len(rem))-1,-1,-1):
        b=V((0,)*6); c=b
        for j,x in enumerate(rem):
            if (subset>>j)&1:b+=x
            else:c+=x
        groups.append([(2*scale-2*high)*one-scale*(2*(ell-S)+3*b),
                       (scale-2*high)*one-scale*(ell-S+c)])
    return [low*one-scale*S,(5*scale-8*high)*one+8*scale*(S-ell)],groups


def stages(low,high,ps,method=assign,masks=tuple(range(1,16)),measure=Jensen):
    acc=count=0
    for mask in masks:
        tests,groups=method(low,high,mask)
        ok,ps=union(ps,[tests])
        if not ok:continue
        if method==assign:groups+=[gates(low,high,mask)[2:]]
        inside,extra=union(ok,groups)
        ps+=extra
        for P in inside:
            for T in triang(P):
                d=det(T)
                if d:
                    acc+=measure(T,d); count+=1
    return F(acc,gn.scale),count,ps


def sweep(low,high,ps,measure=Jensen):
    g3,c3,ps=stages(low,high,ps,measure=measure)
    g2,c2,ps=stages(low,high,ps,center,masks=(5,6,9,10,11,12,13,14),measure=measure)
    g1,c1,ps=stages(low,high,ps,first,measure=measure)
    return [low,high,endpoint(g3),endpoint(g2),endpoint(g1),
            endpoint(g3+g2+g1),c3,c2,c1,len(ps)]


if __name__=='__main__':
    if not __debug__:raise RuntimeError('Enable assertions')
    ps=uncovered()
    print("Uncovered",len(ps),flush=True)
    for n in range(80,350,10):
        print(*sweep(n,n+10,ps),flush=True)
