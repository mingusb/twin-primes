"""Check every interval (X,2X] up to a given endpoint using integer events.
Compare with direct trial division for the first few hundred intervals.
Only diagnostic counts, no extrapolation or use as a proof."""
import argparse
from array import array
from math import isqrt

def least_factors(n):
    factors = array("I", [0]) * (n + 1)
    for p in range(2, isqrt(n) + 1):
        if not factors[p]:
            for j in range(p * p, n + 1, p):
                if not factors[j]:
                    factors[j] = p
    return factors

def trial(n):
    out = []
    d = 2
    while d * d <= n:
        while n % d == 0:
            n //= d
            out.append(d)
        d += 1
    if n > 1:
        out.append(n)
    return out

def independently(x):
    result = [0, 0, 0]
    for p in range(x + 1, 2*x + 1):
        if len(trial(p)) != 1:
            continue
        factors = trial(p+2)
        if factors[0]**4 > 2*x+2:
            result[len(factors)-1] += 1
    return tuple(result)

def scan(n):
    factors = least_factors(2*n+2)
    delta = [array("i", [0]) * (n+2) for _ in range(3)]
    for p in range(2, 2*n+1):
        if factors[p]:
            continue
        q = factors[p+2] or p+2
        # p/2 <= X < p and 2X+2 < q^4. All endpoints exact.
        a, b = (p+1)//2, min(n, p-1, (q**4-3)//2)
        if b < a:
            continue
        m = p+2
        k = 0
        while factors[m]:
            m //= factors[m]
            k += 1
        assert k in range(3)
        delta[k][a] += 1
        delta[k][b+1] -= 1
    del factors
    plus, zero, minus, fake, missed = 0, 0, 0, 0, 0
    last_pos, last_zero, last_no, last_miss = None, None, None, None
    t = two = three = 0
    d1, d2, d3 = delta
    print("X,twins,two,three,score")
    marks = {2**i for i in range(n.bit_length())} | {10**i for i in range(len(str(n)))} | {127,n}
    for x in range(1, n+1):
        t += d1[x]
        two += d2[x]
        three += d3[x]
        if x <= 512 or x in (997, 1234, 9876):
            assert (t, two, three) == independently(x)
        s = -9*t + 3*two - three
        if x in marks:
            print(x,t,two,three,s,sep=",")
        if s > 0:
            plus += 1
            last_pos = (x,t,two,three,s)
            if t:
                missed += 1
                last_miss = last_pos
        elif s == 0:
            zero += 1
            last_zero = (x,t,two,three,s)
        else:
            minus += 1
        if not t:
            last_no = (x,t,two,three,s)
            fake += (s <= 0)
    print("# positive, zero, negative",plus,zero,minus)
    print("# last positive, zero, no twins",last_pos,last_zero,last_no)
    print("# nonpositive without twins, positive with twins, last miss",fake,missed,last_miss)

if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("maximum",type=int,nargs="?",default=10_000_000)
    scan(p.parse_args().maximum)
