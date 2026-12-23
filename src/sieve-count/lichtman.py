"""Rational check for the separate Lichtman k=2 route in LICHTMAN.md."""
from fractions import Fraction as Q
from math import comb, factorial, prod

from poly import det
from verify import log_upper


def compositions(n, k):
    if k == 1:
        yield (n,)
    else:
        for a in range(n+1):
            for rest in compositions(n-a, k-1):
                yield (a,) + rest


def moment(vertices, centers, depth=24, den=3420):
    d = len(vertices)-1
    k = len(centers)
    assert all((den*(b-v[i])) % b == 0
               for i,b in enumerate(centers) for v in vertices)
    A = [[den*(b-v[i])//b for v in vertices] for i,b in enumerate(centers)]
    # Products of the first j+1 reciprocal factors, homogeneous parts.
    old = [{(0,)*(d+1): 1} for _ in range(k)]
    total = Q(1)
    for n in range(1,depth+1):
        T = 0
        new = [{} for _ in range(k)]
        for alpha in compositions(n,d+1):
            prev = [(i, alpha[:i]+(x-1,)+alpha[i+1:])
                    for i,x in enumerate(alpha) if x]
            val = 0
            for j in range(k):
                val += sum(A[j][i]*old[j][beta] for i,beta in prev)
                new[j][alpha] = val
            T += val*prod(factorial(x) for x in alpha)
        total += Q(T*factorial(d),den**n*factorial(n+d))
        old = new
    r = Q(max(abs(x) for row in A for x in row),den)
    ratio = r*Q(depth+k+1,depth+2)
    assert ratio < 1
    tail = comb(depth+k,k-1)*r**(depth+1)/(1-ratio)
    return total+tail


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    v = [(24,24,24,24),(36,30,18,18),(36,36,12,12),
         (36,36,16,12),(36,36,16,16)]
    assert det([p+(1,) for p in v]) == 48*factorial(4)
    vertices = [p+(119-sum(p),120-sum(p)) for p in v]
    centers = [30,30,18,18,19,20]
    J4 = Q(204**2*48, prod(centers))*moment(vertices,centers)
    assert J4 < Q(".016896")
    J61 = Q(204**2*183, 5*16**4*61440)
    J62 = Q(204**2*64, 45*30*256*12**4*11)
    K = Q("3.4") + (J4+J61+J62)/102
    assert K < Q("3.40017")
    print("Switched coefficient <=", K)
    for b,margin in [(".75",".297732"),(".687121",".000003")]:
        score = Q("1.2759") - Q("3.40017")*log_upper(Q(b))
        print("b =",b,"margin >=",score.numerator*10**9//score.denominator,"/10^9")
        assert score > Q(margin)


if __name__ == "__main__":
    main()
