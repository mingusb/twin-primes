"""Two partial divisor searches for p+2. Never query the primality of p+2.
Exact integer cutoffs. Check the result independently against factor.csv.
"""
from array import array
from math import isqrt
from pathlib import Path
import csv


def primes_up_to(limit):
    out = bytearray(b'\x01') * (limit+1)
    out[:2] = bytes(2)
    for q in range(2, isqrt(limit)+1):
        if out[q]:
            out[q*q::q] = bytes((limit-q*q)//q+1)
    return out


def first_removed(q, limit):
    # Find the first multiple of q for which n**99 > q**200.
    lo, hi = q, limit//q+1
    ceiling = q**200
    while hi-lo > 1:
        mid = (hi+lo)//2
        if (mid*q)**99 > ceiling:
            hi = mid
        else:
            lo = mid
    return hi*q


def run(top=10_000_000):
    with Path(__file__).with_name("factor.csv").open() as f:
        known = {int(row["X"]): int(row["twins"])+int(row["close_products"])
                 for row in csv.DictReader(s for s in f if not s.startswith("#"))}
    prime = primes_up_to(2*top)
    limit = 2*top+2
    strict = bytearray(b'\x01')*(limit+1)
    small = bytearray(limit+1)
    for q in range(2, isqrt(limit)+1):
        if not prime[q]:
            continue
        if q**5 <= limit:
            assert q < 256
            for j in range(q, limit+1, q):
                if not small[j]:
                    small[j] = q
        if q**200 > limit**99:
            break
        start = first_removed(q, limit)
        if start <= limit:
            strict[start::q] = bytes((limit-start)//q+1)
    a = array('i',[0]) * (top+2)
    b = array('i',[0]) * (top+2)
    for p in range(2,2*top+1):
        if not prime[p]:
            continue
        n = p+2
        u,v = (p+1)//2,min(p-1,top)
        q = small[n]
        stop = min(v,(q**5-3)//2) if q else v
        if u <= stop:
            a[u] += 1
            a[stop+1] -= 1
        if strict[n]:
            b[u] += 1
            b[v+1] -= 1
    loose = close = fail = empty = 0
    low, denom, first = 1,1,1
    print("X,loose,strict,one_in_twenty")
    for x in range(1,top+1):
        loose += a[x]
        close += b[x]
        assert 0 <= close <= loose
        if x in known:
            assert close == known[x]
        if x <= 512 or x in (997,1234,9876):
            nums = [p+2 for p in range(x+1,2*x+1) if prime[p]]
            for m,i,j in [(loose,2*x+2,5),(close,None,200)]:
                def survives(n):
                    q = 2
                    while (q**j <= i if i else q**j < n**99):
                        if n%q == 0:
                            return False
                        q += 1
                    return True
                assert m == sum(map(survives,nums))
        if not loose:
            empty += 1
        if close*denom < low*loose:
            low,denom,first = close,loose,x
        if 20*close < loose:
            fail += 1
        if x in known or 20*close < loose:
            print(x,loose,close,int(20*close>=loose),sep=",")
    print("# endpoints checked, failures, empty",top,fail,empty)
    print("# first minimum X, strict, loose",first,low,denom)


if __name__ == '__main__':
    run()
