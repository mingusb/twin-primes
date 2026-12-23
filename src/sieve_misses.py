"""Find the first missed positive interval and the false survivors explaining it."""
from math import isqrt
from sieve_benchmark import factors

def inspect(tests, end=1000):
    fac = {n:factors(n) for n in range(2, 2*end+3)}
    def prime(n): return len(fac[n]) == 1
    def ok(n): return all(n==d or n%d for d in tests)
    for x in range(3,end+1):
        pool = [p+2 for p in range(x+1,2*x+1) if prime(p) and len(fac[p+2]) <= 2]
        twins = [n for n in pool if prime(n)]
        if not twins: continue
        pairs = [(q,r) for q in range(2,isqrt(2*x+2)+1) if prime(q)
                 for r in range(max(q,(x+2)//q+1),(2*x+2)//q+1)
                 if ok(q*r-2) and ok(r)]
        if len(pairs)>=len(pool):
            errors = [(q,r,q*r-2,fac[q*r-2],fac[r]) for q,r in pairs
                      if not prime(r) or not prime(q*r-2)]
            assert len(pairs)-len(errors) == len(pool)-len(twins)
            return dict(X=x,candidates=len(pool),actual=len(twins),
                        ceiling=len(pairs),false_survivors=errors)
if __name__ == '__main__':
    import sys
    print(inspect([int(x) for x in sys.argv[1:]]))
