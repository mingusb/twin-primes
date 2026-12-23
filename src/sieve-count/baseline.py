"""Certified upper bound for the three-prefix sieve constant."""
from fractions import Fraction as Fr
from functools import lru_cache
from math import factorial, lcm, prod
from poly import V, basis, initial, partition, union, split, det, triang, q3


t,u,v,r,one = basis(4)
ell = t+u+v+r


def cells():
    # Initial polytope: cone 0 <= v <= u <= t <= 1 and 2v <= r <= 2v+1.
    points = [V(((1,)*n+(0,)*(3-n)+(2*(n==3)+z,1)))
              for n in range(4) for z in (0,1)]
    P = initial(points,[one-t,t-u,u-v,v,r-2*v,one-(r-2*v)])
    P,_ = partition(P,[one-5*t,500*v-one,5*one-8*ell])
    _, parts = union([P], q3(t,u,v,ell,one))
    return parts


W = 10**18
M = 10**6
roundscale = 10**20


def up(a,b):
    return -((-a)//b)


def tables(n=2**15,stop=11,steps=32):
    # A(s)=-s²F'(s)/(2e^gamma), B(s)=s²f'(s)/(2e^gamma).
    # Fixed point enclosures, endpoints j/n, using composite trapezoids.
    A=[(W,W)]*(n+1)
    B=[(2*W,2*W)]*(n+1)
    def term(j, source):
        lo,hi=source[(j-n)%(n+1)]
        den=(j-n)**2
        return j*lo//den,up(j*hi,den)
    def advance(j,source,prev,cur,initial):
        now=term(j,source)
        cur[0]+=prev[0]+now[0]
        cur[1]+=prev[1]+now[1]
        lower=initial-cur[1]//2-(cur[1]%2)
        upper=initial-cur[0]//2+up(W,n*n)
        assert upper >= max(lower,0)
        return (max(0,lower),upper), now
    b0=term(2*n,A)
    a0=term(3*n,B)
    ac=[0,0]
    bc=[0,0]
    data=[None]*(2*steps)+[(2*W,2*W)]
    for j in range(2*n+1,stop*n+1):
        z,b0=advance(j,A,b0,bc,2*W)
        B[j%(n+1)]=z
        if j%(n//steps)==0:
            data.append(z)
        if j>3*n:
            z,a0=advance(j,B,a0,ac,W)
            A[j%(n+1)]=z
    return data


def first_term():
    z=Fr(1,17)
    m=12
    I=sum(2*z**(2*i+j+2)/((2*i+1)*(2*i+j+2))
          for i in range(m) for j in range(m))
    rem=2*z*z*(z**m+z**(2*m))/((1-z*z)*(1-z))
    return Fr(16,5)*(1+I+rem)


def tail(B,n,k=10):
    # Integral over r >= k v bounded using B(k).
    # Integral over t,u <= .5*log(100)^2 < 12 and integral 1/v² <= 500.
    return Fr(2*12*500*B[k*n][1], k*W)


@lru_cache(None)
def chebyshev(B,d):
    """Exact majorant to x^-2 when 1<=x<=B, z=(B+1-2*x)/(B-1)."""
    T0,T1=[1],[0,1]
    for i in range(2,d+1):
        T0,T1=T1,[a-b for a,b in zip([0]+[2*x for x in T1], T0+[0,0],strict=True)]
    zz=Fr(B+1,B-1)
    norm=sum(v*zz**i for i,v in enumerate(T1))
    # Q(z)=(T_d(zz)-T_d(z))/(zz-z)
    Q=[0]*d
    Q[-1]=T1[-1]
    for i in range(d-2,-1,-1):
        Q[i]=T1[i+1]+zz*Q[i+1]
    assert Q[0]*zz==norm-T1[0]
    Q=[a*2/((B-1)*(norm-1)) for a in Q]
    P=[Fr(0)]*(2*d-1)
    for i,a in enumerate(Q):
        for j,b in enumerate(Q):
            P[i+j]+=a*b
    terms=[P[k]*24/((k+1)*factorial(k+5)*M**k) for k in range(len(P))]
    den=lcm(*(v.denominator for v in terms))
    return [int(v*den) for v in terms],den


def moments(x,y,L,coeffs):
    # A single coefficient array for the complete homogeneous polynomials
    # and a second array for their linear-weighted counterparts.
    size=len(coeffs)
    f=[[1]]+[[0]*(i+1) for i in range(1,size)]
    g=[[0]*(i+1) for i in range(size)]
    for a,b,c in zip(x,y,L,strict=True):
        prev=f[0]
        for k in range(1,size):
            row=f[k]
            row[0]+=b*prev[0]
            row[k]+=a*prev[-1]
            for j in range(1,k):
                row[j]+=b*prev[j]+a*prev[j-1]
            prev=row
        g[0][0]+=c
        prev=g[0]
        for k in range(1,size):
            row=g[k]
            z=f[k]
            row[0]+=b*prev[0]+c*z[0]
            row[k]+=a*prev[-1]+c*z[k]
            for j in range(1,k):
                row[j]+=b*prev[j]+a*prev[j-1]+c*z[j]
            prev=row
    return sum(coeffs[k]*sum(factorial(j)*factorial(k-j)*v for j,v in enumerate(row))
               for k,row in enumerate(g))


def evaluate(T,determinant,j,n,left,right):
    t0=min(Fr(p[0],p[2]) for p in T)
    u0=min(Fr(p[1],p[2]) for p in T)
    B=max(max(up(p[i]*a.denominator,p[2]*a.numerator) for p in T)
           for i,a in ((0,t0),(1,u0)))
    B=max(B,2)
    d={2:6,3:8,4:9,5:10,6:11,7:12,8:13}.get(B,14)
    assert B<=10
    coeffs,den=chebyshev(B,d)
    def norm(i,a):
        return [up(((B+1)*p[2]*a.numerator-2*p[i]*a.denominator)*M,
                    (B-1)*p[2]*a.numerator) for p in T]
    x,y=norm(0,t0),norm(1,u0)
    assert all(-M<=z<=M for z in x+y)
    L=[up(left*(j*p[2]-n*p[3])+right*(n*p[3]-(j-1)*p[2]),p[2])
       for p in T]
    num=moments(x,y,L,coeffs)
    assert num>0
    return up(roundscale*2*determinant*num*t0.denominator*u0.denominator,
              24*prod(p[2] for p in T)*W*den*t0.numerator*u0.numerator)


def run(n=32,k=11,grid=2**15):
    assert grid%n==0
    B=tables(grid,k,n)
    initial=first_term()+tail(B,n,k)
    print("First term and tail upper bounds",first_term(),tail(B,n,k),
          "B(k) interval scaled by", W, "is",B[-1],flush=True)
    parts=cells()
    total=count=0
    for j in range(2*n+1,k*n+1):
        left=up(B[j-1][1]*n*n,(j-1)**2)
        right=up(B[j][1]*n*n,j**2)
        todo=[]
        for P in parts:
            a,b=split(P,j*v-n*r)
            if b:todo.append(b)
            if a:
                for T in triang(a):
                    D=det(T)
                    if D:
                        total+=evaluate(T,D,j,n,left,right)
                        count+=1
        parts=todo
        if j%n==0:
            print("through",Fr(j,n),"simplices",count,
                  "partial scaled up by 10^12", up((initial+Fr(total,roundscale))*10**12,1),flush=True)
    return initial+Fr(total,roundscale)


if __name__=="__main__":
    base=run()
    print("Certified three-prefix upper bound",base)
    assert base < Fr(32657,10000)
