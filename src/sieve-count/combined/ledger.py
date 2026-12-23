"""Updated actual-twin ledger. Run after prices.py, eight.py and the sieve proofs."""
from fractions import Fraction as F
from functools import lru_cache
from certify import (H,logb,endpoint,omega,sweep,table,total,MU,T0,T1,A,B,C,D,R)
from mass_credit import BASE, H as unit, global_mass,credit,raw

G=F('15.430528360332')   # eight.py, including auxiliary cutoff errors
Q0=F('.02495757')        # Ibarra (9.8)
K=F('3.237328')          # every positive pair correction switched price
KE=F('3.234215')         # every exceptional pair switched price


@lru_cache(None)
def full(l,h,u):
    if l==h:return F(0),F(0)
    return sweep(l,h,u,n=8192)


@lru_cache(None)
def omega_bound():
    return omega()


@lru_cache(None)
def old_exception(n=8192):
    # Ibarra c=.211, use the improved price for t in [.2,.211].
    a=F('.2')
    assert 4<(1-2*C)/A<(1-2*a)/A<5
    c=omega_bound()
    assert KE*c/A > 2/(R(C)-C)
    step=(C-a)/n
    value=0
    for i in range(n):
        l=a+i*step
        h=l+step
        diff=KE*c/A*logb(2*h/R(h),True)-2/R(l)*logb(l/(R(l)-l))
        assert diff>0
        value+=(diff*H/l).__ceil__()
    return step*value/H


@lru_cache(None)
def remove_exception(c,n=2048):
    assert MU<=c<=C
    if c==C:return F(0)
    step=(C-c)/n
    value=0
    for i in range(n):
        l=c+i*step
        h=l+step
        value+=(H*logb(2*l/R(l))/h).__floor__()
    return KE*omega_bound()/A*step*value/H


@lru_cache(None)
def signed_change(l,h,b,n=16384):
    """Lower bound for integral log((R_t-b)/b) dt/(t R_t), with orientation."""
    if l==h:return F(0)
    neg=l>h
    if neg:l,h=h,l
    assert 2*b<R(h)
    step=(h-l)/n
    value=0
    for i in range(n):
        a=l+i*step
        z=a+step
        if neg:
            value-=(H*logb((R(a)-b)/b,True)/(a*R(z))).__ceil__()
        else:
            value+=(H*logb((R(z)-b)/b)/(z*R(a))).__floor__()
    return step*value/H


def calculate(rows,cint,tint,dint,step=100):
    c,t,d=[F(v,100000) for v in [cint,tint,dint]]
    assert MU<=c<=C<T0<=t<d<=D
    assert d<F(2,7) and 2*B<R(t) and 2*A<R(d)
    assert 1 < R(d)/A-1 < R(MU)/A-1 < F('2.3')
    assert (R(t)-B)/A>1
    w=tuple(map(sum,zip(full(MU,d,A),full(MU,c,A),full(MU,t,B))))
    J=total(rows,w)
    cut=signed_change(T0,t,B)+signed_change(D,d,A)
    E=old_exception()-remove_exception(c)
    M=global_mass(cint,tint,dint)
    gain,boxes=credit(cint,tint,dint,step)
    pay=F(BASE,unit)*M-gain
    pre=G+E+pay-2*(cut+J)+F(5,10**10)
    print('Cuts',cint,tint,dint,flush=True)
    for label,val,upper in [('G',G,True),('adjusted E',E,True),('C',cut,False),('J',J,False),
                            ('M',M,True),('four-prime credit',gain,False),('payment',pay,True),
                            ('subtotal before 2Q',pre,True),('final with Ibarra Q',(pre-2*Q0)/5,True)]:
        print('  ',label,'<=' if upper else '>=',endpoint(val,not upper),flush=True)
    return pre


def main():
    if not __debug__:raise RuntimeError('Enable assertions')
    xp=raw()
    assert max(xp[210:275])<=K*unit
    assert max(xp[200:211])<=KE*unit
    rows=table(2*K)
    for c,t,d in ((21100,26400,27500),(21100,26100,27307),(21000,26231,27420)):
        calculate(rows,c,t,d)


if __name__=='__main__':main()
