"""Combine independent prices for a fixed prime or a proper subproduct.

Run after extended.py and the extra rows listed in HYBRID.md. Outputs are
normalized to H(x) for each unit of unsieved product mass x/log x.
"""
from fractions import Fraction as F
import csv
from pathlib import Path
from certify import logb, endpoint, H
from hybrid import extra
from check_table import check

root=Path(__file__).resolve().parent


def d(x):
    return min(1-x,(2+3*x)/5)


def dmin(a,b):
    return min(d(a),d(b))


def ybonus(l,h,panels=256):
    D=dmin(l,h)
    # Also take the pointwise guaranteed constant level hat d from the third placement.
    const=max(D, min(1-h-F(5,24),(2+3*(l+F(1,5)))/5))
    if D<=F('.6') and (h<=F('.125') or l>=F('.225')):
        return F(0)
    if l>=F('.225'):
        return extra(D)
    step=F(1,120*panels)
    total=0
    for j in range(panels):
        p=F('.2')+j*step
        q=p+step
        B=max(const,dmin(l+p,h+q))
        if q<=l:
            B=max(B,p+F('.625')-h)
        if B<=3*q: continue
        assert B<=F('.625')
        val=2*logb((B-2*q)/q)/(q*(B-p))
        total+=(H*val).__floor__()
    return max(extra(const),F(total,H)*step)


def rows():
    known={}
    for filename in ('slots5.csv','slots_extra.csv'):
        with (root/filename).open() as f:
            for row in csv.reader(f):
                if row[0].startswith('n'):continue
                l,h=map(int,row[:2])
                a,b,c,g,k=map(F,row[2:])
                assert a+b+c == g and k+g==F('3.246034')
                assert h==l+5 and l not in known
                known[l]=k
    assert sorted(known)==list(range(80,410,5))
    with (root/'hybrid.csv').open() as f:
        raw=list(csv.reader(f))[1:]
    check()
    tab=[tuple(map(F,row)) for row in raw]
    return known,tab


def costs(step):
    known,tab=rows()
    assert step in (1,5)
    for i in range(80,500,step):
        l,h=F(i,1000),F(i+step,1000)
        D=dmin(l,h)
        z=known.get(i-i%5,F('3.246034'))
        k=min(y[-2] for y in tab if y[0]<=D)
        K=min(k,z)
        gain=ybonus(l,h)
        prim=K-gain
        alt=''
        if D>=F('.6'):
            slope=max(y[-1] for y in tab if y[0]>=D)
            alt=2/D-slope
            prim=min(prim,alt)
            alt=endpoint(alt,False)
        yield (i,i+step,endpoint(D),endpoint(z,False),endpoint(k,False),
               endpoint(K,False),endpoint(gain),alt,endpoint(prim,False))


def main():
    if not __debug__:raise RuntimeError('Enable assertions')
    for step in (5,1):
        name='prices'+str(step)+'.csv'
        fields='n1000_min,n1000_max,d_min,slot_cap,hybrid_cap,K200,bonus,direct_cap,Kprime'
        data=list(costs(step))
        with (root/name).open('w') as f:
            print(fields,file=f)
            for row in data: print(*row,sep=',',file=f)
        print(name,len(data),flush=True)
        if step==1:
            for l,h in [(80,120),(120,140),(140,275),(200,211),(210,275),(246,280),
                        (275,310),(310,334),(334,350),(350,375),(375,400),(400,500)]:
                r=max((x for x in data if l<=x[0]<h),key=lambda x:F(x[-1]))
                print(l,h,'max',r[-1],'at',r[0],flush=True)


if __name__=='__main__':main()
