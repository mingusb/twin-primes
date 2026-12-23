"""Certified lower bound on the gain from the fourth Buchstab step."""
from itertools import chain
from math import prod
from fractions import Fraction as Fr
from poly import V, basis, det, initial, level, partition, q3, split, triang, union


t, u, v, w, r, one = basis(5)
h = t + u + v
ell = h + w + r
scale = 10**20
unit = 10**10


def H_lower(s):
    """Lower bound for -s² F'(s) / (2 exp(gamma)), 3 <= s <= 5."""
    assert 3 <= s <= 5
    z = (s-3)/(s-1)
    m = 18
    a = sum(z**(2*i+1)/(2*i+1) for i in range(m))
    tail = z**(2*m+1)/((2*m+1)*(1-z**2))
    b = sum(2*z**(2*i+j+2)/((2*i+1)*(2*i+j+2))
            for i in range(m) for j in range(32))
    return 1 + b - (3-z)*(a+tail)


def improved(index):
    """Test C(S) >= ell and all insertion constraints at C(S)."""
    S = w
    rem = []
    for j, x in enumerate((t, u, v)):
        if (index >> j) & 1:
            S += x
        else:
            rem.append(x)
    tests = level(S, ell, one)
    partial = S
    for x in rem:
        tests += level(S, partial + 2*x, one)
        partial += x
    return tests


def cells():
    points = ([one] + [V((*([1]*n), *([0]*(5-n)), 5)) for n in (1, 2, 3)]
              + [V((1, 1, 1, 1, i, 5)) for i in (1, 5)])
    P = initial(points, [one-5*t, t-u, u-v, v-w, r-w, 5*w-r])
    P, _ = partition(P, [500*w-one, ell-h-2*v])
    # S = t+w, u+v+w, u+w, t+u+w, t+v+w, in that order.
    parts, _ = union([P], [improved(i) for i in (1, 6, 2, 3, 5)])
    _, parts = union(parts, q3(t, u, v, ell, one))
    parts, _ = union(parts, q3(t, u, v, h+2*v, one))
    return parts


def jensen(T, d, chart):
    """Integral of 2/(t u v w r²) over a simplex, lower rounded down.

    In projective coordinates with scale coordinate 'chart', the integrand
    remains 2/(T U V W R²) with the scale factor replaced by 1. The affine
    coordinate becomes the old homogeneous denominator divided by the scale.
    The volume in that chart is d/(5! times the product of the scales).
    """
    den = prod(p[chart] for p in T)
    factors = [den // p[chart] for p in T]
    b = [sum(p[i]*a for p, a in zip(T, factors, strict=True)) for i in range(5)]
    return scale * 2 * (6*den)**6 * d // (120 * den * prod(b) * b[-1])


def refine(T, d, depth):
    """Bisect using an edge far apart in the direction of log-gradient."""
    if depth == 0:
        return jensen(T, d, 5)
    den = prod(p[-1] for p in T)
    nums = [[p[i] * (den // p[-1]) for i in (0,1,2,3,4,4)] for p in T]
    sums = list(map(sum, zip(*nums, strict=True)))
    M = prod(sums)
    scores = [sum(x*(M//s) for x,s in zip(row,sums,strict=True)) for row in nums]
    i, j = min(range(6), key=scores.__getitem__), max(range(6), key=scores.__getitem__)
    if i == j:
        return jensen(T, d, 5)
    p, q = T[i], T[j]
    mid = q[-1]*p + p[-1]*q
    # Leave the midpoint unnormalized. The determinants follow by linearity.
    return (refine(T[:i]+(mid,)+T[i+1:], d*q[-1], depth-1)
            + refine(T[:j]+(mid,)+T[j+1:], d*p[-1], depth-1))


def tangent(a, b):
    """Return integers A, B with 0 <= A-B*s <= unit*H(s) for a<=s<=b."""
    if b == 3:
        return unit, 0
    s = (a+b)/2
    z = (s-3)/(s-1)
    m = 18
    log_lower = 2*sum(z**(2*i+1)/(2*i+1) for i in range(m))
    log_upper = log_lower + 2*z**(2*m+1)/((2*m+1)*(1-z**2))
    slope = lambda L: s*((s-1)/(s-2) - L)/(s-1)**2
    A = int((H_lower(s)+s*slope(log_upper))*unit)
    B = int(slope(log_lower)*unit) + 1
    assert A >= b*B >= 0
    return A, B


def weighted_jensen(T, d, A, B):
    if B == 0:
        return A*jensen(T,d,5)
    den = prod(p[-1] for p in T)
    Z = [p*(den//p[-1]) for p in T]
    m = [A*p[3]-B*p[4] for p in Z]
    M = sum(m)
    assert min(m) >= 0 and M > 0
    b = [sum(p[i]*(M+k) for p,k in zip(Z,m,strict=True)) for i in range(5)]
    return scale*2*d*M*(7*den*M)**7 // (120*den*6*den*prod(b)*b[3]*b[4])


def integral(n=8, depth=4):
    parts = cells()
    acc = count = 0
    for j in range(3*n, 5*n + 1):
        A,B = tangent(Fr(j-1,n),Fr(j,n))
        todo = []
        total = 0
        for P in parts:
            a, b = split(P, j*w-n*r)
            if b:
                todo.append(b)
            if not a:
                continue
            for T in triang(a):
                d = det(T)
                if d:
                    total += (unit*refine(T,d,depth) if j==3*n else weighted_jensen(T,d,A,B))
                    count += 1
        acc += total
        parts = todo
        if (j-3*n) % max(n//2, 1) == 0:
            print(f"s <= {Fr(j,n)}: {count} simplices, >= 0.{acc*10**14//(scale*unit):014d}",
                  flush=True)
    assert not parts
    return Fr(acc, scale*unit)


if __name__ == "__main__":
    gain = integral()
    print("Certified gain >=", gain)
    assert gain > Fr(1831, 100000)
