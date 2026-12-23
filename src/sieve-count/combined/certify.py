"""Run python3 -B certify.py for the rational checks in AUDIT.md.

This script checks the twofold integrals and the final ledger. To recheck the
3.246034 rectangular switched coefficient also run ../verify.py in its folder.
"""
from fractions import Fraction as F
from math import factorial, lcm

H = 10**20
LOG_TERMS = 22
assert 4 * (2*LOG_TERMS+1) * 3**(2*LOG_TERMS+1) > 9 * H


def logscaled(a, b, upper=False):
    """Outward-rounded integral H*log(a/b), for integer b <= a <= 4b."""
    assert 0 < b <= a <= 4*b
    if a > 2*b:
        return logscaled(a, 2*b, upper) + logscaled(2, 1, upper)
    # v=(a-b)/(a+b)<=1/3. Outward-round each of the first 22 terms.
    p, q = a-b, a+b
    p2, q2 = p*p, q*q
    rv = 0
    for j in range(1, 2*LOG_TERMS, 2):
        rv += (2*H*p + (j*q-1 if upper else 0))//(j*q)
        p *= p2
        q *= q2
    return rv + int(upper)  # remaining series times H is less than 1


def logb(x, upper=False):
    return F(logscaled(x.numerator, x.denominator, upper), H)


def midpoint(a, b, r, n, positive):
    """Scaled midpoint sum for the two direct terms in B, z variable."""
    assert 2 <= a <= b <= r-1 <= 3
    d = lcm(a.denominator, b.denominator, r.denominator)
    stride = int((b-a)*d)
    start = 2*n*int(a*d) + stride
    d *= 2*n
    R = int(r*d)
    total = 0
    for i in range(n):
        z = start + 2*i*stride
        L = logscaled(z-d, d, not positive)
        if positive:
            # log(z-1)*(1/z+1/(r-z)).
            total += L * R*d // (z*(R-z))
        else:
            # log(z-1)/z.
            total += (L * d + z - 1)//z
    return (b-a)*F(total, n*H)


def correction(s, r, K, c, original=False, n=1024):
    """B lower bound with normalized switched coefficient K (Ibarra's convention)."""
    assert 2 < s < 3 and 3 <= r <= 4 and r*(1-1/s) >= 2
    assert r > s and 0 < K and 0 < c
    x0 = r*(1-1/s)
    m = -midpoint(F(2), r-1, r, n, False)
    m += midpoint(x0, r-1, r, n, True)/2
    # Bound the combined midpoint error by (2+7/2)/(24*n^2).
    m -= F(6,24*n*n)
    L = logb(r/s, True)
    switched = c*((r+s)*L - 2*(r-s))
    if original:
        assert c == F(4,7)
        # For phi0=2 the nonconstant part only occurs above u0.
        u0 = 4*(2-1/s)/15
        if u0 < 1/s:
            assert u0 >= 1/r
            switched += (1/(2*s-3) - c)*L*logb(1/(s*u0),True)*(1/s-u0)/u0**2
    else:
        # phi >= 2+1/s on the row with actual R_t/u-1 <= s.
        assert s >= F(23,10) and s*(2+1/s)-3 >= 2
    return m - K*switched/8


ROWS = [39458,39367,39275,39183,39090,38997,38902,38808,38712,38615,
        38518,38420,38321,38221,38120,38019,37916,37812,37708,37602,
        37495,37387,37277,37167,37055,36942,36828,36712,36595,36477,
        36357,36235,36112,35988,35862,35734,35605,35474,35341,35206,
        35070,34932,34791,34649,34505,34359,34211,34061,33908,33754,
        33597,33438,33277,33114,32948,32781,32611,32438,32264,32087,
        31907,31726,31542,31357,31169,30979,30787,30593,30397,30199]
OLD = [(3938,17500),(3845,16800),(3744,14450),(3632,11050),
       (3504,7300),(3358,3720),(3190,1000)]


def old_table():
    rows = []
    for j,(r,h) in enumerate(OLD,23):
        s = F(j,10)
        hmin = correction(s, F(r,1000), F('6.54'), F(4,7), True)
        assert hmin > F(h,10**6)
        rows.append((s,F(h,10**6)))
    return rows


def table(K):
    c = F('.567144')
    assert logb(1/c, True) < c
    assert len(ROWS) == 70
    rows = []
    for j,r in enumerate(ROWS,230):
        s = F(j,100)
        h = correction(s,F(r,10000),K,c)
        assert h > 0
        rows.append((s,F((h*H).__floor__(),H)))
    return rows


def constant_term(rows):
    return sum(rows[i][1]*logb(rows[i][0]/rows[i-1][0]) for i in range(1,len(rows)))


MU, A, B, C, T0, T1, D = map(F,('.210','.12313','.163','.211','.24589','.264','.275'))
K = F('3.246034')


def R(t):
    return min((1-t)/2,1-F(5,2)*t)


def sweep(a,b,u,n=4096):
    """Integrals of log(2.3 u/(R(t)-u))/(tR(t)) and 1/(tR(t))."""
    s = F('2.3')
    assert MU <= a < b <= D
    assert u in (A,B) and u < a and 2*u < R(b)
    assert R(a)/(1+s) < A < R(b)/2
    d = (b-a)/n
    numer = denom = 0
    for i in range(n):
        l = a+i*d
        v = R(l)
        weight = 1/((l+d)*v)
        denom += (weight*H).__floor__()
        numer += (weight*H*logb(s*u/(v-u))).__floor__()
    return numer*d/H,denom*d/H


def total(rows,w):
    assert rows[0][0] == F('2.3')
    return w[0]*rows[0][1]+w[1]*constant_term(rows)


def cutoff_credit(n=16384):
    """Ibarra (10.1) at the published endpoints."""
    d = (T1-T0)/n
    result = 0
    for i in range(n):
        l = T0+i*d
        h = l+d
        result += (logb((R(h)-B)/B)*H/(h*R(l))).__floor__()
    return d*result/H


def omega():
    # Tabulate upper bounds for omega on intervals of length 1/n.
    # For i>=2n, use (1+integral of omega from 1 to (i+1)/n-1)/(i/n).
    n = 32768
    sums = [0]
    for i in range(n,5*n):
        v = H*n if i < 2*n else H*n+sums[i+1-2*n]
        y = (v+i-1)//i
        sums.append(sums[-1]+y)
        if i >= 4*n:
            assert y < F('.5616')*H
    return F('.5616')


def exceptional(n=8192):
    """Ibarra (9.2), in units with exp(gamma) divided out."""
    a = F('.2')
    assert 4 < (1-2*C)/A < (1-2*a)/A < 5
    c = omega()
    assert K*c/A > 2/(R(C)-C)
    d = (C-a)/n
    result = 0
    for i in range(n):
        l = a+i*d
        h = l+d
        diff = K*c/A*logb(2*h/R(h),True) - 2/R(l)*logb(l/(R(l)-l))
        assert diff >= 0
        result += (diff*H/l).__ceil__()
    return d*result/H


def euler():
    n = 2**17
    gl = sum(H//i for i in range(1,n+1))/F(H)-17*logb(F(2),True)-F(1,2*n)
    assert gl > 0
    val = sum(gl**j/factorial(j) for j in range(17))
    assert val > F('1.78107241798')
    return F('1.78107241798')


def endpoint(x, lower=True):
    q = x*10**12
    y = q.__floor__() if lower else q.__ceil__()
    sign = '-' if y < 0 else ''
    y = abs(y)
    return sign+f'{y//10**12}.{y%10**12:012d}'


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    ew = euler()
    ledger_gamma = F('1.78107212')
    assert ew >= ledger_gamma and F('5.81637')/ew > K
    old = old_table()
    new = table(2*K)
    add = sweep(T0,T1,B)
    terms = [sweep(MU,D,A),sweep(MU,C,A),sweep(MU,T1,B)]
    together = tuple(map(sum,zip(*terms)))
    print("Original h_T, extra G4+G6 >",endpoint(total(old,add)))
    print("Original h_T, full J >",endpoint(total(old,together)))
    print("New h_T(2.3) >",endpoint(new[0][1]))
    print("Updated h, extra G4+G6 >",endpoint(total(new,add)))
    J = total(new,together)
    E = exceptional()
    cutoff = cutoff_credit()
    print("Updated h, full J >",endpoint(J))
    print("Updated L_T / exp(gamma) <",endpoint(E,False))
    print("Updated (10.1) C >",endpoint(cutoff))
    assert cutoff > F('.038429937') and E < F('.016609302')/ew
    print("Original G6 rectangle minorant >",endpoint((T1-T0)*(B-A)*old[0][1]/F('.008639')))
    for mass in map(F,['.195422655864','.195338893222']):
        def ledger(den=ew,L=E,credit=J,cap=K,change=cutoff):
            return ((F('27.4829')/den+L+cap*mass)/5
                    -F(2,5)*(F('.02495757') + change + credit) + F(1,10**10))
        oldL = F('.016609302')/ledger_gamma
        oldC = F('.038429937')
        oldK = F('5.81637')/ledger_gamma
        oldJ = F('.008069424')
        oldBaseline = ledger(ledger_gamma,oldL,oldJ,oldK,oldC)
        print("Mass",mass)
        print("  Ibarra <",endpoint(oldBaseline,False))
        print("  + G6 rectangle <",endpoint(oldBaseline-F(2,5)*F('.00146264611'),False))
        print("  + G4+G6 only <",endpoint(oldBaseline-F(2,5)*total(old,add),False))
        print("  Full h plus new K <",endpoint(ledger(ledger_gamma,oldL,J,K,oldC),False))
        print("  With E and C <=",endpoint(ledger(ledger_gamma),False))
        print("  All updates <=",endpoint(ledger(),False))


if __name__ == '__main__':
    main()
