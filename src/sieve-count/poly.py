"""Rational certificates for piecewise-affine sieve integrations.

All coordinates are exact homogeneous integers, in the order given in each
caller, with a positive final coordinate. No numerical polytope library is used.
"""
import itertools
import math
from fractions import Fraction as Fr


class V(tuple):
    """A linear form or a homogeneous vertex."""

    def __add__(self, other):
        return V(a + b for a, b in zip(self, other, strict=True))

    def __neg__(self):
        return V(-a for a in self)

    def __sub__(self, other):
        return self + (-other)

    def __mul__(self, scale):
        return V(a * scale for a in self)

    __rmul__ = __mul__

    def norm(self):
        d = math.gcd(*self)
        return V(a // d for a in self)

    def __matmul__(self, other):
        return sum(a * b for a, b in zip(self, other, strict=True))


def basis(d):
    return [V(int(i == j) for i in range(d+1)) for j in range(d+1)]


def initial(points, cuts):
    """Map each vertex to the bit mask of its active supporting planes."""
    assert all(a @ p >= 0 for a in cuts for p in points)
    return {p: sum(1 << i for i, a in enumerate(cuts) if a @ p == 0)
            for p in points}


def split(P, a):
    """Cut a convex polytope by a>=0. Boundaries have zero volume.

    Edges are exactly the pairs such that no other vertex lies on all shared
    supporting planes. A cut only creates vertices on edges. Faces inherited
    from earlier cuts need not be irredundant.
    """
    if P is None:
        return None, None
    pos, neg, zero = [], [], []
    for p, mask in P.items():
        diff = a @ p
        (pos if diff > 0 else neg if diff < 0 else zero).append((p, mask, diff))
    if not neg:
        return P, None
    if not pos:
        return None, P
    k = 1 << max(P.values()).bit_length()
    on_plane = {p: mask | k for p, mask, _ in zero}
    for p, m, dp in pos:
        for q, n, dq in neg:
            common = m & n
            if common.bit_count() < len(p)-2:
                continue
            if any((m0 & common) == common and p0 != p and p0 != q
                   for p0, m0 in P.items()):
                continue
            pt = (dp * q - dq * p).norm()
            assert pt[-1] > 0 and a @ pt == 0 and pt not in on_plane
            on_plane[pt] = common | k
    return (on_plane | {p: m for p, m, _ in pos},
            on_plane | {p: m for p, m, _ in neg})


def partition(P, conditions):
    """Intersection and a disjoint decomposition of its complement in P."""
    outside = []
    for a in conditions:
        P, Q = split(P, a)
        if Q:
            outside.append(Q)
        if not P:
            break
    return P, outside


def union(polys, groups):
    """Disjoint by first satisfied group, with all cuts nonnegative."""
    inside = []
    for conditions in groups:
        new = []
        for p in polys:
            match, rest = partition(p, conditions)
            if match:
                inside.append(match)
            new += rest
        polys = new
    return inside, polys


def triang(P, dim=None):
    """Pulling triangulation by cones over non-incident facets.

    Duplicate restrictions are skipped. Lower-dimensional faces yield only
    determinant zero, so they can safely be traversed and discarded as well.
    """
    if dim is None:
        dim = len(next(iter(P))) - 1
    if len(P) < dim + 1:
        return
    if len(P) == dim + 1:
        yield tuple(P)
        return
    if dim == 0:
        return
    anchor = max(P, key=lambda q: P[q].bit_count())
    planes = 0
    for mask in P.values():
        planes |= mask
    planes &= ~P[anchor]
    seen = set()
    while planes:
        j = planes & -planes
        planes -= j
        face = {q: k for q, k in P.items() if k & j}
        key = frozenset(face)
        if len(face) < dim or key in seen:
            continue
        seen.add(key)
        for base in triang(face, dim-1):
            yield (anchor,) + base


def det(rows):
    """Absolute determinant by Bareiss elimination with exact division."""
    x = [list(row) for row in rows]
    d = 1
    for i in range(len(x)-1):
        if x[i][i] == 0:
            for k in range(i+1, len(x)):
                if x[k][i]:
                    x[i], x[k] = x[k], x[i]
                    break
            else:
                return 0
        m = x[i]
        for j in range(i+1, len(x)):
            n = x[j]
            for k in range(i+1, len(x)):
                n[k], rem = divmod(n[k] * m[i] - n[i] * m[k], d)
                assert rem == 0
        d = m[i]
    return abs(x[-1][-1])


def level(x, y, one):
    """The two half-spaces expressing C(x) >= y."""
    return [one + x - 2*y, 2*one - 3*x - 2*y]


def q3(t, u, v, y, one):
    """Pascadi (5.8) at delta -> 0: A >= y iff any group holds."""
    return [[one + t - 2*y],
            level(t+u, y, one),
            level(t+u+v, y, one),
            [5*one - 3*v - 8*y, one - 2*u - y],
            level(t+v, y, one) + level(t+v, t+2*u+v, one),
            level(u+v, y, one) + level(u+v, 2*t+u+v, one)]
