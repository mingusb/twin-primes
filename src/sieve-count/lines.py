"""Upper-rounded unsigned and signed one-dimensional sieve terms.
All operations here are integer or rational. No floating point quadrature.
"""
from fractions import Fraction as Q
from functools import lru_cache
from math import prod

D=Q(5,8)
grid=10**5
@lru_cache(None)
def log_digit(x):
    assert 1<=x<=2
    z=(x-1)/(x+1)
    n=21
    a=2*sum(z**(2*i+1)/(2*i+1) for i in range(n))
    return a,2*z**(2*n+1)/((2*n+1)*(1-z*z))

def log_constant(x):
    assert x>0
    k=0
    while x<1:
        k-=1
        x*=2
    while x>2:
        k+=1
        x/=2
    x0,r=log_digit(x)
    h,t=log_digit(Q(2))
    return x0+k*h,r+abs(k)*t

def piece(l,r,lam,terms,sign,degree=21):
    # Integrate 2 sign log(product L_i^sign_i)/(t lambda(t)) in the cell.
    a=(l+r)/2
    h=(r-l)/2
    assert h>0
    def data(f):
        m=f(a)
        assert m>0 and f(l)+f(r)==2*m
        return m,f(r)/m-1
    b,v=data(lam)
    u=h/a
    fs=[(data(f),s) for f,s in terms]
    it=prod(x**s for (x,_),s in fs)
    c,err=log_constant(it)
    rho=max([u,abs(v)]+[abs(x) for (_,x),_ in fs])
    if rho>Q(1,5):
        return piece(l,a,lam,terms,sign,degree)+piece(a,r,lam,terms,sign,degree)
    # Generating function for the reciprocal of the quadratic denominator.
    z=[Q(1)]
    for n in range(1,degree+1):
        z.append(-u*z[n-1]+(-v)**n)
    # Logarithm centered at the affine midpoint.
    L=[c]+[-sum(s*(-w)**j for (_,w),s in fs)/j for j in range(1,degree+1)]
    value=sum(sum(z[k-j]*L[j] for j in range(k+1))/(k+1)
              for k in range(0,degree+1,2))
    # Absolute upper bound on all coefficients beyond degree.
    n=degree+1
    limit=max(len(terms),abs(c))*(n+1)**2*rho**n/(1-rho*Q(n+2,n+1)**2)
    return 4*h/(a*b)*(sign*value+limit+err/(1-rho)**2)

def upper_base(a):
    s=D/a
    assert 3<s<Q(51,10)
    z=(s-3)/(s-1)
    n=50
    val=sum(2*z**(2*i+j+2)/((2*i+1)*(2*i+j+2))
            for i in range(n) for j in range(n))
    tail=2*z*z*(z**n+z**(2*n))/((1-z*z)*(1-z))
    return 2/D*(1+val+tail+max(0,s-5)**4/Q(576))

def main(alpha=12313,beta=16300,d0=26096,e0=27434):
    a,b,c,d,e=map(lambda x:Q(x,grid),[alpha,beta,20000,d0,e0])
    m=Q(1,4)
    assert a<b<c<d<e and m<e and Q(2,7)>e
    assert 2*b<min((1-d)/2,1-5*d/2) and 2*a<1-5*e/2
    assert Q(1,5)<D-2*c and D-2*c>b
    assert D-2*a<4*a and (1-c)/2-2*a<2*a
    assert D>3*c and D>5*a
    f=lambda t:D-t
    g=lambda t:(1-t)/2
    p=lambda t:1-5*t/2
    def lower(l,r,lam):
        return piece(l,r,lam,[(lambda t:lam(t)-a,1),(lambda t:a,-1)],-1)
    def inner(l,r,lam,y):
        return piece(l,r,lam,[(y,1),(lambda t:lam(t)-a,1),
                    (lambda t:a,-1),(lambda t:lam(t)-y(t),-1)],1)
    # F has a small initial correction when the index is greater than three.
    corr=(D-5*a)**4/(144*a**5)
    triangle=inner(a,b,f,lambda t:t)
    def split(l,r,fun):
        return ((fun(l,min(r,m),g) if l<m else 0)+(fun(max(m,l),r,p) if r>m else 0))
    return (upper_base(a),upper_base(b),lower(a,c,f),split(c,d,lower),
            split(d,e,lower),
            triangle+inner(b,c,f,lambda t:t)+corr,split(c,d,lambda l,r,q:inner(l,r,q,lambda t:b)),
            triangle+inner(b,c,f,lambda t:b)+corr)

def up(x,z=10**12):
    return -((-x*z)//1)

if __name__=='__main__':
    if not __debug__:raise RuntimeError
    v=main()
    print([up(x) for x in v])
    print(up(sum(a*b for a,b in zip(v,(4,1,3,2,1,1,1,1),strict=True))))
