"""Finite diagnostic for the two parity weights. NumPy for the sample, SciPy for quadrature.
Each comparison uses the same divisor cutoffs as cutoff_scan. Neither weight enforces
primality of n−2. These sample calculations do not enter the Lean proofs.
"""
from math import gcd, isqrt, log
import numpy as np
from scipy.integrate import quad
from cutoff_scan import primes_up_to, first_removed


def volume(k, a):
    # Symmetric integral, with k ordered coordinates counted once after division by k!.
    if k == 1:
        return 1.0
    if k == 2:
        return log((1-a)/a)
    return quad(lambda t: volume(k-1, a/(1-t))/(k*t*(1-t)),
                a, 1-(k-1)*a, epsabs=1.e-11)[0]


def factors(x):
    n0, last = x+3, 2*x+2
    n0 += int(n0 % 2 == 0)
    rem = np.arange(n0, last+1, 2, dtype=np.int64)
    weights = np.ones(len(rem))
    parity = np.zeros(len(rem),dtype=np.uint8)
    loose = np.ones(len(rem),dtype=bool)
    strict = loose.copy()
    primes = primes_up_to(isqrt(last))
    def hits(start,q):
        m = max(start,(n0+q-1)//q*q)
        if not m%2:
            m += q
        return slice((m-n0)//2,None,q)
    for q in range(3,len(primes),2):
        if not primes[q]:
            continue
        row = hits(q,q)
        weights[row] *= (q-1)/(q-2)
        if q**5 <= last:
            loose[row] = False
        strict[hits(first_removed(q,last),q)] = False
        d = q
        while d <= last:
            part = hits(d,d)
            rem[part] //= q
            parity[part] ^= 1
            d *= q
    large = rem>1
    weights[large] *= (rem[large]-1)/(rem[large]-2)
    parity[large] ^= 1
    assert not (strict & ~loose).any()
    return n0,weights,parity,loose,strict


def check(x):
    n0,w,parity,loose,strict = factors(x)
    if x <= 4096:
        from turn_scan import trial
        for i in range(len(w)):
            n = n0+2*i
            facts = trial(n)
            val = 1.
            for q in set(facts):
                val *= (q-1)/(q-2)
            assert abs(val-w[i])<1e-12 and parity[i] == len(facts)%2
            assert loose[i] == (facts[0]**5>2*x+2)
            assert strict[i] == (facts[0]**200>=n**99)
    for j in (0,1):
        g = w*(parity==j)
        den = g.sum()
        l = g[loose].sum()
        u = g[strict].sum()
        errs = []
        for d in (3,5,7,9,15,21,35,105):
            phi = sum(gcd(t,d)==1 for t in range(1,d+1))
            off = (-n0 * pow(2,-1,d))%d
            errs.append(abs(g[off::d].sum()/den - 1/phi))
        yield (x, "even" if not j else "odd", l*log(x)/x,
               u*log(x)/x, u/l, 20*u/l-1, max(errs))


def report():
    print("X,model,loose_normalized,strict_normalized,survival,score,max_abs_error_eight_divisors")
    for x in (4096,65536,1048576,10000000):
        for item in check(x):
            print(*item,sep=",")
    for name,l,u in [("even",volume(2,.2)+volume(4,.2),volume(2,.495)),
                     ("odd",1+volume(3,.2),1.)]:
        print("limit",name,l,u,u/l,20*u/l-1,"",sep=",")


if __name__ == "__main__":
    report()
