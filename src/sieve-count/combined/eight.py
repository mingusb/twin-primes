"""Rigorous upper bound for the eight signed terms using an unsieved anchor."""
from fractions import Fraction as F
from math import factorial,prod
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
import baseline as bs
from poly import V, initial, partition, split, union, q3, triang, det
from certify import H, logb, A,B,MU,endpoint
from anchor import anchor

L = F(5,8)
t,u,v,r,one = bs.t,bs.u,bs.v,bs.r,bs.one
ell = t+u+v+r


def high(z,a):
    return a.denominator*z-a.numerator*one


def parts():
    points = [V(((1,)*j+(0,)*(3-j)+(2*(j==3)+q,1))) for j in range(4) for q in (0,1)]
    P = initial(points,[one-t,t-u,u-v,v,r-2*v,one-(r-2*v)])
    P,_ = partition(P,[-high(t,MU),500*v-one,5*one-8*ell])
    _,ps = union([P], q3(t,u,v,ell,one))
    regions = [
        (5,[-high(t,A)]),
        (4,[high(t,A),-high(t,B),-high(u,A)]),
        (3,[high(t,A),-high(t,B),high(u,A),-high(v,A)]),
        (2,[high(t,A),-high(t,B),high(u,A),high(v,A)]),
        (3,[high(t,B),-high(u,A)]),
        (2,[high(t,B),high(u,A),-high(u,B),-high(v,A)]),
        (1,[high(t,B),high(u,A),-high(u,B),high(v,A)]),
        (1,[high(t,B),high(u,B),-high(v,A)]),
    ]
    out = []
    for P in ps:
        for scale,conditions in regions:
            Q,_ = partition(P,conditions)
            if Q:
                out.append((scale,Q))
    return out


def evaluate(T,determinant,j,n,left,right):
    t0=min(F(p[0],p[2]) for p in T)
    u0=min(F(p[1],p[2]) for p in T)
    b=max(max(bs.up(p[i]*a.denominator,p[2]*a.numerator) for p in T)
           for i,a in ((0,t0),(1,u0)))
    b=max(b,2)
    degree={2:8,3:11,4:13,5:15,6:16,7:17,8:18}.get(b,20)
    assert b <= 15, b
    coeffs,den=bs.chebyshev(b,degree)
    scale=bs.M
    def norm(i,a):
        return [bs.up(((b+1)*p[2]*a.numerator-2*p[i]*a.denominator)*scale,
                    (b-1)*p[2]*a.numerator) for p in T]
    x,y=norm(0,t0),norm(1,u0)
    assert all(-scale<=z<=scale for z in x+y)
    weights=[bs.up(left*(j*p[2]-n*p[3])+right*(n*p[3]-(j-1)*p[2]),p[2])
       for p in T]
    num=bs.moments(x,y,weights,coeffs)
    assert num>0
    return bs.up(bs.roundscale*2*determinant*num*t0.denominator*u0.denominator,
              24*prod(p[2] for p in T)*bs.W*den*t0.numerator*u0.numerator)


def triple(n=64,k=11,grid=2**15):
    assert grid%n==0
    Btab=bs.tables(grid,k,n)
    assert 7*logb(F(2),True) - logb(F(128,105)) < F('4.8')
    # r > 1/2 - t/2 - u - v >= .185-v, r >= k*v. Thus r > .185*k/(k+1).
    # The overlapping terms have total weight <= 5.
    assert k==11 and F('.5')-3*MU/2==F('.185')
    extra=5*2*F(Btab[k*n][1],bs.W)/F('.185')*(k+1)/k*F('4.8')**3/6
    ps=parts()
    print('Polytopes',len(ps),'tail <',endpoint(extra,False),flush=True)
    total=count=0
    for j in range(2*n+1,k*n+1):
        left=bs.up(Btab[j-1][1]*n*n,(j-1)**2)
        right=bs.up(Btab[j][1]*n*n,j**2)
        todo=[]
        for m,P in ps:
            keep,rest=split(P,j*v-n*r)
            if rest:todo.append((m,rest))
            if keep:
                for T in triang(keep):
                    determinant=det(T)
                    if determinant:
                        total+=m*evaluate(T,determinant,j,n,left,right)
                        count+=1
        ps=todo
        if j%n==0:
            print("through",F(j,n),"simplices",count,
                  "partial <=",endpoint(extra+F(total,bs.roundscale),False),flush=True)
    return extra+F(total,bs.roundscale)



def gamma_upper():
    n=2**17
    g=sum((H+i-1)//i for i in range(1,n+1))/F(H)-17*logb(F(2))-F(1,2*(n+1))
    assert 0 < g < 1
    value=sum(g**j/factorial(j) for j in range(20))+2*g**20/factorial(20)
    assert value < F('1.7810724181')
    return F('1.7810724181')


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    ew=gamma_upper()
    z=anchor()
    print("Anchor <=",endpoint(z,False),flush=True)
    assert z < F("15.243303651880")
    delta=triple()
    print("Total weighted triple correction <=",endpoint(delta,False))
    assert delta < F(".187226")
    # Replacing all tiny e-cutoff evaluations by the common level costs less than this.
    err=F(1,10**10)
    assert 2*500*50*10**2*2/F(39*factorial(38)) < err
    print("G/exp(gamma) <=",endpoint(z+delta+err,False))
    print("G <=",endpoint((z+delta+err)*ew,False))
    assert (z+delta+err)*ew < F("27.4829")


if __name__=='__main__':
    main()
