"""Finite table comparing the populations in Chen and in Li and Liu.

All cutoffs refer to the first prime. Two independent counts by least
factor and by generating prime products must agree, including squares.
"""
from math import isqrt
from array import array
import json

from cutoff_scan import primes_up_to


def counts(x=10**6):
    if x < 2:
        raise ValueError('positive prime range required')
    y = x + 2
    prime = primes_up_to(y)
    lpf = array('I', range(y + 1))
    for r in range(isqrt(y), 1, -1):
        if prime[r]:
            for m in range(r*r, y+1, r):
                lpf[m] = r
    twins = chen = restricted = 0
    for p in range(2, x + 1):
        if not prime[p]:
            continue
        n = p + 2
        if lpf[n] == n:
            assert prime[n]
            twins += 1
            chen += 1
            restricted += 1
        else:
            r = lpf[n]
            q = n // r
            if q > 1 and lpf[q] == q:
                chen += 1
                restricted += int(r**4 <= q**3)
    products = limited = 0
    for r in range(2, isqrt(y)+1):
        if prime[r]:
            for q in range(r, y//r + 1):
                if prime[q] and prime[r*q-2]:
                    products += 1
                    limited += int(r**4 <= q**3)
    pairs = sum(prime[p] * prime[p+2] for p in range(2, x+1))
    if (pairs, pairs + products, pairs + limited) != (twins, chen, restricted):
        raise ArithmeticError("population checks disagree")
    return dict(first_prime_cutoff=x, twins=twins, at_most_two_factors=chen,
                r_fourth_le_q_cubed=restricted)


if __name__ == '__main__':
    print(json.dumps(counts(), indent=2))
