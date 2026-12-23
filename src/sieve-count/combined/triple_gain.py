"""Rational lower sums for the saving in Ibarra's rows 12, 13, 14.
Assumes the three-factor price transfer described in ANALYTIC.md.
The independent results of the earlier rectangle check can also be used.
"""
import csv
from fractions import Fraction as F
from pathlib import Path

Q=10**12
K=3246034000000
def prices():
    a=[K]*1001
    with (Path(__file__).parent/'prices1.csv').open() as stream:
        for i,row in enumerate(csv.DictReader(stream),80):
            assert int(row["n1000_min"])==i and int(row["n1000_max"])==i+1
            price=F(row["Kprime"])*Q
            assert 0<price<=K and price.denominator==1
            a[i]=int(price)
        assert i==499
    return a

def savings(m=3):
    assert m>=1
    k=prices()
    h=1000*m
    p=[k[i//m] for i in range(h)]
    # On a square, v=1-t-u ranges over two consecutive mesh intervals.
    pp=[max(p[i-1],p[i]) for i in range(h)]
    for row,l,r,a in ((12,F(1,12),F(1,3),F(1,3)),(13,F(5,36),F(2,7),F(2,7)),
                      (14,F(2,7),F(1,3),None)):
        count=acc=0
        for i in range((l*h).__ceil__(),int(r*h)):
            for j in range(i+1 if a is None else (a*h).__ceil__(),(h-i-3)//2+1):
                # u <= v throughout, t <= u, Jacobian lower bound h^3/((i+1)(j+1)(h-i-j)).
                ell=h-i-j
                R=K-min(p[i],p[j],pp[ell-1])
                acc+=R*h*10**10//((i+1)*(j+1)*ell)
                count+=1
        yield row,count,F(acc,10**10*Q)
if __name__=='__main__':
    if not __debug__:
        raise SystemExit("Assertions required")
    data=list(savings(12))
    for (row,_,q),goal in zip(data,['.010015434209','.008658387887','.000780114490'],strict=True):
        assert q>=F(goal),row
    for r,c,q in data:print(r,c,q,float(q))
    saving=sum((2 if r==14 else 1)*q for r,_,q in data)
    g=(F('9.068382')-F('.000015')+F('.00045383')+F('.002741819')
       -F('3.246034')*F('3.964504662')/F('3.26566')+saving)/4
    assert saving>=F('.020234051076')
    assert g>=F('1.287779')
    assert g-F('3.246034')*F('.287682073')>=F('.353953')
    assert g-F('3.236490787')*F('.287682073')>=F('.356698')
    print('Coefficients before final outward rounding')
    for v in [saving,g,g-F('3.246034')*F('.287682073'),g-F('3.236490787')*F('.287682073')]:
        print(v,float(v))
