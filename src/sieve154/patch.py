"""Exact certificate for changing ten independent entries in the Song-Yue form.

The discovery optimizer is immaterial. Verify both positive definite forms
and the analytic accounting directly with rationals and integer elimination.
"""
import argparse
import json
import re
from fractions import Fraction as F
from pathlib import Path
import tables as tb
import gap_margin as gm

# First 2 by 2: increments. Last two columns: new absolute entries.
# Index order 1,49,97,98 in the paper. All entries are in units 10^-14.
DATA=((-38445286,-417272485,-96460940794685,-6472652427115),
      (0,1482567660,25060692656794,12901790491381),
      (0,0,11311170040837028,-6365716519660270),
      (0,0,0,11099692028105092))

def patch(text,data=DATA):
    original,auxiliary=tb.matrices(text)
    m=[r[:] for r in original]
    p=[r[:] for r in auxiliary]
    coords=(0,48,96,97)
    for r,i in enumerate(coords):
        for c,j in enumerate(coords):
            v=data[min(r,c)][max(r,c)]
            if max(r,c)>=2:
                v-=original[i][j]
            m[i][j]+=v
            p[i][j]+=v
    # The ordinary trace on the masked profiles requires these zeros.
    assert all(m[i][j]==0 for i in range(96) if i not in coords for j in (96,97))
    assert all(a[i][j]==a[j][i] for a in (m,p) for i in range(98) for j in range(98))
    return m,p

def charge(text,data=DATA):
    m,p=patch(text,data)
    pivots=[tb.pivots(mat) for mat in (m,p)]
    assert pivots==[98,98]
    # A.19 gives the limiting values of V², VU, U² including the full mask.
    e={}
    for i,l,h in re.findall(r'^ *E +([1-6]) +([0-9]{25,26}) +([0-9]{25,26}) *$',text,re.M):
        assert int(i) not in e
        e[int(i)]=(F(int(l),10**25),F(int(h),10**25))
    assert len(e)==6
    a,b,c=[F(u,tb.DEN) for u in (data[0][0],data[0][1],data[1][1])]
    # y=(V,V-U). Convert delta y^T y to the basis V²,VU,U².
    coeff=[a+2*b+c,-2*(b+c),c]
    full=sum(max(k*lo,k*hi) for k,(lo,hi) in zip(coeff,(e[1],e[5],e[6]),strict=True))
    # N+R+R^T is supported entirely on the common discarded set.
    def price(i,j):return F(m[i][j],tb.DEN)
    d=price(96,96)+2*price(0,96)
    o=price(96,97)+price(0,97)+price(48,96)
    g=price(97,97)+2*price(48,97)
    on_mask=(d+o,-o,g+o)
    assert min(on_mask)>0
    masked=sum(k*y for k,y in zip(on_mask,(gm.v,gm.u,gm.f),strict=True))
    den=gm.j0+full+masked
    assert 0<den<gm.den
    return dict(source=tb.SOURCE,sha256=tb.SHA,changed_pivots=pivots,
         full_coefficients=[str(q) for q in coeff],full_upper=gm.up(full,23),
         discarded_coefficients=[str(q) for q in on_mask],discarded_upper=gm.up(masked,23),
         denominator_upper=gm.up(den,22),numerator_lower=gm.lo(gm.num,22),
         excess_ppm_lower=gm.ppm(gm.num,den),old_excess_ppm_lower=gm.ppm(gm.num,gm.den),
         comparison='from the specified analytic bounds, with a different weight on 156-gaps')
if __name__=='__main__':
    if not __debug__:raise SystemExit("Assertions required")
    ap=argparse.ArgumentParser()
    ap.add_argument("pdf",type=Path)
    opt=ap.parse_args()
    print(json.dumps(charge(tb.read(opt.pdf)),indent=2))
