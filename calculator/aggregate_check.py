"""Finite cross-checks of Aggregate.lean and the four hypotheses.

Only integer arithmetic and fractions are used. No finite test certifies
a bound for unbounded endpoints. Run from the repository root.
"""
from fractions import Fraction as Q
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from turn_scan import least_factors, trial


def forecast_range(limit):
    # Product through 1,000. Bounding the tail by ALL integers gives 999/1000.
    upper = Q(2)
    for p in range(3, 1001):
        if not limit[p]:
            upper *= 1-Q(1, (p-1)**2)
    # log(2) via twice atanh(1/3), with a geometric upper tail.
    low = 2*sum(Q(1, i*3**i) for i in range(1, 20, 2))
    high = low+2*Q(1, 21*3**21)*Q(9, 8)
    return upper*Q(999, 1000)/high**2, upper/low**2


def test(h, d, n, survivors, triples, near, f, pool, lo, hi):
    return (survivors >= h*hi, triples <= d*lo, near <= n*lo, 100*f <= 79*pool)


def scan(power=24):
    if power < 4:
        raise ValueError("The first interval ends at 2^4.")
    fac = least_factors(max(1000, 2**power + 2))
    low, high = forecast_range(fac)
    runs = far = twins = close = 0
    # Up to 8 the twin starts are 3 and 5. There is no close product.
    print("Y,pool_sum,far_sum,twins_after_8,close_sum,A_retained,A_triples,"
          "B_retained,B_triples,band_A_pool,band_A_far,band_B_retained,"
          "band_B_triples,band_close,band_twins,original_band_Af_Bh_Bd_n,"
          "aggregate_A,aggregate_B,band_G,band_B_pool,band_G_missing_B,band_G_missing_A,GT_caps,GT_margin,"
          "band_strict_retained,band_strict_triples,strict_tests,strict_far")
    a, b, n = (Q(".87960"), Q(".494754")), (Q(".7079"), Q(".309")), Q(".08001")
    for k in range(4, power+1):
        end = 2**k
        lo, hi = low*end/(k*k), high*end/(k*k)
        x = end//2
        alo, ahi = low*x/((k-1)**2), high*x/((k-1)**2)
        u = v = d = e = bands = bandt = bandf = bandp = 0
        bandn = bandtwins = actual = gt = missing = missing_a = 0
        bcut = (end+2)**4
        strict = strict_d = 0
        strict_cut = (end+2)**3
        for p in range(9, end, 2):
            if fac[p]:
                continue
            y = p+2
            q = fac[y] or y
            prime = q == y
            actual += prime
            if end <= 1024:
                factors = trial(y)
                assert q == factors[0] and prime == (len(factors) == 1)
            if p > x and (prime or (not fac[y//q] and q**11 > p**3)):
                gt += 1
                missing += (q**15 <= bcut)
                missing_a += (q**4 <= end+2)
            if q**4 <= end+2:
                continue
            # Four factors are impossible at this cutoff.
            triple = not prime and fac[y//q] != 0
            marked = q**15 > bcut
            if end <= 1024:
                assert triple == (len(factors) == 3)
            u += 1
            v += marked
            d += triple
            e += marked and triple
            if p <= x:
                continue
            if q**11 > strict_cut:
                strict += 1
                strict_d += triple
                if not triple:
                    assert prime or q**11 > p**3
            bands += marked
            bandt += marked and triple
            if not triple:
                bandp += 1
                if prime:
                    bandtwins += 1
                elif q**200 >= y**99:
                    bandn += 1
                else:
                    bandf += 1
        assert strict - strict_d <= gt
        assert gt - missing <= bands - bandt <= bandp
        assert gt - missing_a <= bandp
        if x >= 2**11:
            assert missing_a == 0
        if x >= 2**44:
            assert missing == 0
        caps = 100*bandf <= 79*bandp and 5*bandn <= gt
        margin = 100*bandtwins - gt
        if not missing_a and caps:
            assert margin >= 0
        runs += bandp
        far += bandf
        twins += bandtwins
        close += bandn
        assert runs == far+twins+close and twins == actual
        assert runs >= u-d >= v-e
        for pool in (u-d, v-e):
            assert 21*pool-100*close-(100*far-79*runs) <= 100*(twins+2)
        # Original interval test and two cumulative alternatives.
        band = test(*b, n, bands, bandt, bandn, bandf, bandp, alo, ahi)
        agg_a = test(*a, n, u, d, close, far, runs, lo, hi)
        agg_b = test(*b, n, v, e, close, far, runs, lo, hi)
        bits = ''.join(str(int(band[j])) for j in [3, 0, 1, 2])
        strict_tests = test(Q(".65318"), Q(".252633"), n, strict, strict_d,
                            bandn, bandf, bandp, alo, ahi)[:3]
        far_ok = 5000*bandf <= 4001*bandp
        if all(strict_tests):
            assert 5*bandn < gt
            if far_ok and not missing_a:
                assert bandtwins >= Q(".0000192906")*alo
        print(end, runs, far, twins, close, u, d, v, e,
              bandp, bandf, bands, bandt, bandn, bandtwins, bits,
              int(all(agg_a)), int(all(agg_b)), gt, bands-bandt, missing, missing_a,
              int(caps), margin, strict, strict_d,
              ''.join(str(int(t)) for t in strict_tests), int(far_ok), sep=',')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Assertions must be enabled.")
    scan(*(int(s) for s in sys.argv[1:]))
