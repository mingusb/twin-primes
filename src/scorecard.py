"""Exact two-cutoff points and log-score intervals on the same fifth-root pool."""
from pathlib import Path
import csv
from fractions import Fraction
from mean_check import checked_mass
from turn_scan import least_factors


def audit():
    with Path(__file__).with_name("cutoff.csv").open() as stream:
        rows = {int(t["X"]): (int(t["loose"]),int(t["strict"]))
                for t in csv.DictReader(line for line in stream if not line.startswith("#"))}
    for loose, strict in rows.values():
        assert 0 < loose and 0 <= strict <= loose
        assert 19*strict - (loose-strict) == 20*strict - loose
        assert (19*strict >= loose-strict) == (Fraction(strict,loose) >= Fraction(1,20))
    assert 20*Fraction(8001,100000)/Fraction(162,100)-1 == -Fraction(11,900)
    assert 21*Fraction(8001,100000) > Fraction(162,100)
    assert Fraction(495,1000) + Fraction(505,1000)/20 == Fraction(52025,100000)
    limit = max(rows)
    fac = least_factors(2*limit+2)
    print("X,loose,strict,rejected,net_points,log_scale,log_lower_units,log_upper_units")
    for x in (5,49,2**12,2**16,2**20,2**23,limit):
        size,scale,lo,hi,_ = checked_mass(x,fac,cutoff_power=5)
        loose, strict = rows[x] if x in rows else (10,2)
        assert size == loose
        direct = sum(1 for p in range(x+1,2*x+1)
                     if fac[p] == 0 and (fac[p+2] or (p+2))**200 >= (p+2)**99)
        assert direct == strict
        points = 19*strict - (loose-strict)
        assert lo*1000 <= (495*loose+505*strict)*scale
        if lo*100000 >= 52025*loose*scale:
            assert points >= 0
        print(x,size,strict,size-strict,points,scale,lo,hi,sep=",")


if __name__ == "__main__":
    audit()
