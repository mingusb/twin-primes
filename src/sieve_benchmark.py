#!/usr/bin/env python3
"""Reproduce the finite examples in the paper and check against direct enumeration."""
from math import isqrt
from sieve_mine import ROOT, evaluate, load


def factors(n):
    for d in range(2,isqrt(n)+1):
        if n%d==0:
            return (d,)+factors(n//d)
    return (n,)


def verify(end=1000):
    windows=list(range(3,end+1))
    methods=load([ROOT/"sieves.toml"])
    baseline=evaluate(methods,windows)
    direct=evaluate(load([ROOT/"sieves-joint.toml"]),windows)
    fac={n:factors(n) for n in range(2,2*end+3)}
    def prime(n):
        return len(fac[n])==1
    def count(q,x,tests):
        def ok(n):
            return all(d==n or n%d for d in tests)
        return sum(ok(r) and ok(q*r-2) for r in range(max(q,(x+2)//q+1),(2*x+2)//q+1))
    rows=[]
    for x,a,b in zip(windows,baseline,direct,strict=True):
        primes=[p for p in range(x+1,2*x+1) if prime(p)]
        pool=sum(len(fac[p+2])<=2 for p in primes)
        n=sum(prime(p+2) for p in primes)
        q=[u for u in range(2,isqrt(2*x+2)+1) if prime(u)]
        A,B,J=[[count(u,x,tests) for u in q] for tests in ((2,3),(2,5),(2,3,5))]
        whole=min(sum(A),sum(B))
        mixed=sum(min(s,t) for s,t in zip(A,B))
        joint=sum(J)
        assert [sum(A),sum(B)]==list(a['upper_by_method'].values())
        assert pool==a['pool']==b['pool']
        assert pooled_safe(n,pool,whole,mixed,joint)
        assert mixed==a['combined_upper'] and joint==b['combined_upper']
        assert a['twin_floor']==max(0,pool-mixed) and b['twin_floor']==max(0,pool-joint)
        rows.append(dict(X=x,pool=pool,whole=whole,mixed=mixed,joint=joint,twins=n))
    return rows


def pooled_safe(twins,pool,whole,mixed,joint):
    return pool-twins<=joint<=mixed<=whole


def summary(rows):
    for lo,hi in [(3,100),(101,1000),(3,1000)]:
        part=[r for r in rows if lo<=r['X']<=hi]
        print(lo,hi,len(part),{
          k:sum(r['pool']>r[k] for r in part) for k in ['whole','mixed','joint']},
          'strict',sum(r['mixed']<r['whole'] for r in part),
          'positive',sum(r['twins']>0 for r in part))
    print('first successes from column combination',
          [r['X'] for r in rows if r['mixed']<r['pool']<=r['whole']])


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError("Run without -O to enable the cross-checks")
    summary(verify())
