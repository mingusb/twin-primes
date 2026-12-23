"""Observable predicates for facts.py. True/False award points. None abstains.

A function named test_NAME automatically becomes a registry rule NAME. It gets an
Observation and optional integer arguments. Keep helpers pure. The scorer never
hands rules a factorization, a primality label, or a category.
"""
from functools import lru_cache
from math import isqrt
from typing import NamedTuple


class Observation(NamedTuple):
    n: int
    strict: bool


def test_strict(row):
    """No divisor below n^(99/200) was found."""
    return row.strict


def test_residue(row, modulus, remainder):
    """The number is in the given residue class."""
    if not 0 <= remainder < modulus:
        raise ValueError("require 0 <= remainder < modulus")
    return row.n % modulus == remainder


def test_square(row):
    """The integer square root squares back to the number."""
    return isqrt(row.n)**2 == row.n


def test_cube(row):
    """The number is a perfect cube. Integer comparisons only."""
    n = row.n
    low, high = 1, 1 << ((n.bit_length()+2)//3)
    while low < high:
        t = (low + high)//2
        if t**3 < n:
            low = t + 1
        else:
            high = t
    return low**3 == n


def _fermat(n, base):
    if base < 2:
        raise ValueError("Fermat base must be at least 2")
    # No evidence when the base vanishes modulo n.
    if base % n == 0:
        return None
    return pow(base, n-1, n) == 1


def test_fermat(row, base):
    """Fermat congruence. Passing it is not a proof of primality."""
    return _fermat(row.n, base)


@lru_cache(maxsize=262144)
def _small_divisor(n):
    """Stop at the cube root even if no divisor has been found."""
    q = 2
    while q*q*q <= n:
        if n % q == 0:
            return q
        q = 3 if q == 2 else q+2
    return None


def test_small(row):
    """Some divisor q > 1 has q³ ≤ n."""
    # close_cube proves that no strict row n>1 has a divisor through n^(1/3).
    if row.strict and row.n > 1:
        return False
    return _small_divisor(row.n) is not None


def test_cofactor(row, count, base):
    """Apply the congruence after removing count cube-root-bounded divisors."""
    if count < 1 or base < 2:
        raise ValueError("positive count and base >= 2 required")
    if count and row.strict and row.n > 1:
        return None
    n = row.n
    for _ in range(count):
        q = _small_divisor(n)
        if q is None:
            return None
        n //= q
    return _fermat(n, base)


def test_cofactor_small(row):
    """A second cube-root-bounded divisor exists after the first removal."""
    if row.strict and row.n > 1:
        return None
    divisor = _small_divisor(row.n)
    return None if divisor is None else _small_divisor(row.n // divisor) is not None


def test_strong(row, count, base):
    """Strong probable-prime residue test after count partial divisions."""
    if count < 0 or base < 2:
        raise ValueError("nonnegative count and base >= 2 required")
    if count and row.strict and row.n > 1:
        return None
    n = row.n
    for _ in range(count):
        q = _small_divisor(n)
        if q is None:
            return None
        n //= q
    if base % n == 0:
        return None
    if n%2 == 0:
        return n == 2
    odd = n-1
    shifts = 0
    while odd%2 == 0:
        odd //= 2
        shifts += 1
    v = pow(base,odd,n)
    if v==1 or v==n-1:
        return True
    for _ in range(shifts-1):
        v = v*v % n
        if v == n-1:
            return True
    return False


def test_divisor(row, q):
    """A proper divisor witnessed within the cube-root bound."""
    if q < 2:
        raise ValueError("divisor must be at least two")
    return q*q*q <= row.n and row.n % q == 0


def test_repeat(row, q):
    """A proper square divisor q² with n > q². At least three factors."""
    if q < 2:
        raise ValueError("divisor must be at least two")
    return q*q < row.n and row.n % (q*q) == 0


def test_four_witness(row,q):
    """q divides n and q⁴ ≤ n. Potential first factor of a four-factor product."""
    if q < 2:
        raise ValueError("divisor must be at least two")
    return q**4 <= row.n and row.n%q == 0


def test_subdivisor(row,q):
    """The first cofactor has q as a proper factor."""
    if q < 2:
        raise ValueError("divisor must be at least two")
    if row.strict and row.n > 1:
        return None
    k = _small_divisor(row.n)
    if k is None:
        return None
    m = row.n // k
    return q < m and m % q == 0


def test_triple_divisor(row,q):
    """A proper cube divisor implies at least four prime factors."""
    if q < 2:
        raise ValueError("divisor must be at least two")
    q3 = q*q*q
    return q3 < row.n and row.n % q3 == 0


def test_euler(row,base):
    """Euler–Jacobi test on the strict pool. An undefined symbol abstains."""
    if base < 2:
        raise ValueError("base must be at least two")
    if not row.strict or row.n % 2 == 0:
        return None
    from residue_math import jacobi
    s = jacobi(base,row.n)
    if s == 0:
        return None
    return pow(base,(row.n-1)//2,row.n) == s % row.n


def test_lucas(row, coefficient):
    """U_(n−Jacobi(D,n))(P,−1) mod n, D=P²+4. Skip ramified cases."""
    if coefficient <= 0:
        raise ValueError("positive Lucas coefficient required")
    if not row.strict or row.n % 2 == 0:
        return None
    from residue_math import jacobi
    n = row.n
    sign = jacobi(coefficient*coefficient + 4,n)
    if sign == 0:
        return None
    # Power t^(n-sign) modulo t²-Pt-1. The coefficient of t is U_(n-sign).
    a,b = 1,0
    for digit in bin(n-sign)[2:]:
        a,b = (a*a+b*b)%n, ((2*a+coefficient*b)*b)%n
        if digit == "1":
            a,b = b,(a+coefficient*b)%n
    return b == 0
