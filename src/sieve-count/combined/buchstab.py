"""Sharper twofold densities. All logarithms are rounded outwards."""
from fractions import Fraction as F
from certify import H, logb,table,ROWS,endpoint
from mass_credit import raw

K=F('3.237328')


def omega_levels(n=65536):
    assert n%2==0
    upper_b=(F('.567144'),F('.5644'),F('.5616'))
    sums=[0]
    for i in range(n,5*n):
        num=H*n if i<2*n else H*n+sums[i+1-2*n]
        y=(num+i-1)//i
        sums.append(sums[-1]+y)
        if i>=3*n:
            assert y < upper_b[1]*H
        if i>=7*n//2:
            assert y < upper_b[2]*H
    return upper_b


def part(r,s,z):
    # Lower bound the integral over t in [max(s,z),r] of log(r/t)log(t/s) dt.
    z=max(z,s)
    if z>=r: return F(0)
    main=(r+z)*logb(r/z)-2*(r-z)
    tail=logb(z/s)*max(F(0),r-z-z*logb(r/z,True))
    return max(F(0),main+tail)


def tables():
    xp=raw()
    assert max(xp[140:280])<=K*10**12
    assert max(xp[210:275])<=K*10**12
    # If p=t+u+v+w, B<=.625, B>=.5 and s=(B-p)/w<=3, then
    # p>=4B/7>=2/7 and t+u>=p/2>=1/7>.14. Use t or t+u.
    assert F(1,7)>F('.14')
    c0,c1,c2=omega_levels()
    base=table(2*K)
    out=[]
    for kind in range(2):
        entries=[]
        for j,(s,h) in enumerate(base):
            r=F(ROWS[j],10000)
            phi=2+1/s if kind==0 else F('1.6')+F('2.4')/s
            assert phi*s-3>=2
            delta=F(0)
            for q,chg in [(F(3),c0-c1),(F(7,2),c1-c2)]:
                z=(q+2)/(phi-1/s)
                delta+=K/4*chg*part(r,s,z)
            entries.append((s,F(((h+delta)*H).__floor__(),H)))
        out.append(entries)
    return out


if __name__=='__main__':
    if not __debug__:raise RuntimeError("Enable assertions")
    a,b=tables()
    print('Pair and fourth densities at s=2.3',endpoint(a[0][1]),endpoint(b[0][1]))
    import actual_q
    # Keep the first width .05 for s<2.3 and the .01 grid above.
    init=[(F(i,100),b[0][1]) for i in range(105,230,5)]
    q=actual_q.compute(init+b)
    print('Fourth twofold saving >=',endpoint(q))
