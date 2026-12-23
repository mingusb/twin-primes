"""Small arithmetic helpers for facts.py. No labels or prime lists are used."""


def jacobi(a,n):
    """Jacobi symbol via quadratic reciprocity, for positive odd n."""
    if n < 1 or n % 2 == 0:
        raise ValueError("Jacobi denominator must be positive and odd")
    a %= n
    s=1
    while a:
        while a % 2 == 0:
            a //= 2
            if n % 8 in (3,5):
                s = -s
        if a % 4 == n % 4 == 3:
            s = -s
        a,n = n%a,a
    return s if n==1 else 0
