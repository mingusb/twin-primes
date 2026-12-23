"""Integer bounds for the average log of the least prime factor.
Logs only suggest an exponent. Every accepted inequality is checked by integer powers.
No count of twins enters the lower bound.
"""
from math import log
from turn_scan import least_factors

try:
    from gmpy2 import mpz
except ImportError:
    mpz = int


def checked_mass(x, fac, scale=1000, *, cutoff_power=4):
    size = mass = nonintegral = 0
    for p in range(x+1, 2*x+1):
        if fac[p]:
            continue
        n = p+2
        q = fac[n] or n
        if q**cutoff_power <= 2*x+2:
            continue
        size += 1
        if n == q:  # n^scale = q^scale
            mass += scale
            continue
        k = int(scale*log(q)/log(n))
        right = mpz(q)**scale
        left = mpz(n)**k
        # The proposal can miss an exact integer by one for perfect squares.
        while left > right:
            left //= n
            k -= 1
        while left*n <= right:
            left *= n
            k += 1
        if not (0 <= k <= scale and left <= right < left*n):
            raise ArithmeticError((n,q,scale,k))
        mass += k
        nonintegral += left < right
    # ceil(2 mass / scale - size), clipped at zero
    forced = max(0, (2*mass+scale-1)//scale-size)
    return size, scale, mass, mass+nonintegral, forced


if __name__ == "__main__":
    factors = least_factors(20_000_002)
    print("X,survivors,scale,lower_units,upper_units,minimum_twins_from_lower_units")
    for x in (5,10,100,1000,10000,100000,1000000,10000000):
        print(x,*checked_mass(x,factors),sep=",")
