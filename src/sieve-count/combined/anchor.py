"""One-dimensional upper terms for the eight signed integrals."""
from fractions import Fraction as F
from certify import A,B,C,MU,D,T0,R,logb,H,endpoint

L=F(5,8)


def Ihigh(z,m=48):
    """Upper bound for z*F(z)/(2*e^gamma), 3<z<6."""
    assert 3<z<6
    h=(z-3)/(z-1)
    val=0
    ps = [h**j for j in range(3*m)]
    for i in range(m):
        for j in range(m):
            val+=(2*H*ps[2*i+j+2]/((2*i+1)*(2*i+j+2))).__ceil__()
    tail=2*h*h*(h**m+h**(2*m))/((1-h*h)*(1-h))
    remainder=max(F(0),z-5)**4/576
    return 1+F(val,H)+tail+remainder


def main_sum():
    z=L-5*A
    uplifts=z**4/(144*A**5)*(1+F(1,4))
    return 2*((4*Ihigh(L/A)+Ihigh(L/B))/L + uplifts)


def lgupper(q):
    if q<1:
        return -lglo(1/q)
    return logb(q,True) if q<=4 else logb(F(4),True)+lgupper(q/4)


def lglo(q):
    assert q>=1
    return logb(q) if q<=4 else logb(F(4))+lglo(q/4)


def scalar(t):
    r=L-t if t<MU else R(t)
    q=A/(r-A)
    if t<T0:
        u=min(t,B)
        q*=u/(r-u)
    if t<C:
        q*=t/(r-t)
    return 2*lgupper(q)/(t*r)


def one_dim(n=4096):
    cuts=(A,B,MU,C,T0,F(1,4),D)
    agg=F(0)
    for a,b in zip(cuts,cuts[1:]):
        d=(b-a)/n
        y=sum((H*scalar(a+F(2*i+1,2)*d)).__ceil__() for i in range(n))
        agg+=d*F(y,H)+2*F(600000,24*n*n)*(b-a)**3
    return agg


def anchor():
    return main_sum()+one_dim()


if __name__=='__main__':
    m=main_sum()
    print("Initial F terms including tiny uplifts <=",endpoint(m,False))
    s=one_dim()
    print("One-dimensional net <=",endpoint(s,False))
    print("Main sum <=",endpoint(m+s,False))
    print("Triple target",endpoint(F('27.4829')/F('1.7810724179902')-m-s))
