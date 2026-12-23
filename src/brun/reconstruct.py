"""Exact finite certificates for the centre-occupancy experiment.

Pass the pinned XZ block file from 10.5281/zenodo.24686577. No arithmetic
in this program uses floating point. A second executable in Lean reads
the original table again. The list of counts is an input to both.
"""
import argparse
import hashlib
import json
import lzma
from math import isqrt
from pathlib import Path
from struct import Struct
from tempfile import TemporaryDirectory

COUNT = {10**16:10304195697298,2*10**16:19831847025792,10**17:90948839353159,
         10**18:808675888577436,4*10**18:3023463123235320,10**19:7237518093734545}
TOTAL = [8845932851606583870445087810664,787856580445094973890123224025552,
         70616429955273062262709840557248156]
NAMES=('lo','hi')
K=10**30
D=10**12
LANES=range(30,35)
B0=[1834700669441*K//10**12,1834700669442*K//10**12]
OLD=18418016967279044313303331*K//10**25
ROW=Struct('<QQQQ')

def require(check,why):
    if not check:
        raise ArithmeticError(why)

def estimates():
    cells=[(D,1,D,1)]*35
    for p in range(5,398):
        if any(p%d==0 for d in range(2,isqrt(p)+1)):
            continue
        shift=(p*p).bit_length()//2
        fresh=[]
        for k,(a,b,c,d) in enumerate(cells):
            A,B,C,F=cells[max(0,k-shift)]
            if C//p*(1<<k)>D*F:
                require(2*(C//p)<=a,'negative upper rate')
                a-=2*(C//p)
                b+=2*F
            c=max(0,c-2*((A+p-1)//p))
            d+=2*B
            if c*(1<<k)<=D*d:
                c=d=0
            fresh.append((a,b,c,d))
        cells=fresh
    return [cells[k][:2] for k in LANES]

def normalize(path,root):
    require(hashlib.sha256(path.read_bytes()).hexdigest()=='f4d044da832be3dff4b86b73972ff231c7a8a740c6f9dcc766ddb155892bb748',
            'wrong Chaffin archive')
    d=hashlib.sha256()
    checks=dict(COUNT)
    b=t=0
    tally=[0,0]
    box=[0,0]
    spans=[0,0]
    lines=estimates()
    hits=[[0]*len(lines) for _ in range(2)]
    with lzma.open(path,'rb') as stream, (root/'0').open('wb') as f0, (root/'1').open('wb') as f1:
        for line in stream:
            d.update(line)
            tag,bl,i,w,c=line.split()
            a,w,n=int(i),int(w),int(c)
            require(b==a and w>0 and 0<=n<=w and w%2==0 and
                    (tag,bl)==(b'twin_A007508:',b'block'),'broken partition')
            b+=w
            t+=n
            if b in checks:
                require(checks.pop(b)==t,'cumulative count')
            if a<10**17:
                require(b<=10**17,'lower boundary')
                continue
            g=int(a>=10**18)
            require(10**(17+g)<=a<b<=10**(18+g),'decade boundary')
            z,lane=max((max(0,3*D*(n-2*e)//r-1),i) for i,(r,e) in enumerate(lines))
            require(2*z<=w,'impossible block')
            hits[g][lane]+=1
            tally[g]+=1
            box[g]+=2*n*(a+z)
            spans[g]+=2*n*(w-2*z)
            (f0,f1)[g].write(ROW.pack(a,b,n,z))
    require(not checks and b==10**19 and d.hexdigest()=='6e4e43183301c388faee5dc14b480f54f65bc1f7492e1450c550a672a857550e',
            'table checksum')
    require(tally==[360003,3600004],'rows')
    return lines,hits,box,spans

def interval(root,g,lo,span):
    path=root/str(g)
    def rows():
        with path.open('rb') as f:
            while block:=f.read(ROW.size*65536):
                yield from ROW.iter_unpack(block)
    moment=TOTAL[g+1]-TOTAL[g]
    need=moment-lo
    excess=span-need
    require(0<need<span,'moment infeasible')
    u=v=0
    for a,b,n,z in rows():
        delta=2*n*(b-a-2*z)
        if not u:
            if need>delta:
                need-=delta
            else:
                u=a+z+(need+n)//(2*n)
        if not v:
            if excess>delta:
                excess-=delta
            else:
                v=isqrt((a-1)*(b-1))
        if u and v:
            break
    require(u*v>0,'tilt')
    x,y=u*u,v*v
    fl=fh=0
    for a,b,n,z in rows():
        r=max(a+z,min(u,b-z))
        fl+=2*K*n*(r*r+x)//r
        d=(a-1)*(b-1)
        r=a+z if d<=y else b-z
        fh+=(2*K*n*((a+b-1-r)*y+r*d)+d-1)//d
    lower=(fl-K*moment)//x
    upper=(fh-K*moment+y-1)//y
    require(0<lower<=upper,'enclosure')
    return dict(u=u,v=v,start=10**(17+g),stop=10**(18+g),moment=moment,
                loBill=fl,hiBill=fh,lo=lower,hi=upper)

def solve(path):
    with TemporaryDirectory(prefix='brun-',dir=path.parent) as tmp:
        root=Path(tmp)
        lines,hits,lo,span=normalize(path,root)
        decades=[interval(root,g,lo[g],span[g]) for g in range(2)]
    ans={key:B0[i]+sum(x[key] for x in decades) for i,key in enumerate(NAMES)}
    return dict(scale=K,lines=lines,lane_histograms=hits,decades=decades,
                partial=ans,excess=ans['lo']-OLD,prefix_17=B0)

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('file',type=Path)
    args=p.parse_args()
    print(json.dumps(solve(args.file),indent=2))

