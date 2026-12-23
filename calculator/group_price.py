"""Construct exact lower sums for the four-factor part of the twin sieve.

Only the Python standard library is used.  The octants and simplices below
can be thrown away or replaced.  The Lean verifier checks the actual
positions, separating planes and integer prices in the resulting file.
"""
from fractions import Fraction as Q
from functools import reduce
from itertools import combinations, product
from math import gcd, lcm, comb
from pathlib import Path
import sys

UNITS = 10**14
CUT = [12313,16300,21100,26400,27500,100000]
PATTERNS = ['02101','11101','10201','01201','03001','10111','02011','11011','01111']
ONES = (1,)*4
AXES = [tuple(int(i==j) for i in range(4)) for j in range(4)]
ZERO = (0,)*4


def scale(row,m):
    return tuple(x*m for x in row)


def diff(a,b):
    return tuple(x-y for x,y in zip(a,b))


def dot(a,b):
    return sum(x*y for x,y in zip(a,b))


def tidy(row):
    d=gcd(*row)
    return tuple(x//d for x in row) if d else row


def minor(a,b,c):
    return (a[0]*(b[1]*c[2]-b[2]*c[1])
            -a[1]*(b[0]*c[2]-b[2]*c[0])
            +a[2]*(b[0]*c[1]-b[1]*c[0]))


def cross(a,b,c):
    def piece(row,j):
        return row[:j]+row[j+1:]
    return tidy(tuple((-1)**j*minor(piece(a,j),piece(b,j),piece(c,j))
                      for j in range(4)))


def start(walls):
    vs=set()
    for triple in combinations(walls,3):
        p=cross(*triple)
        if p==ZERO or sum(p)==0:
            continue
        if sum(p)<0:
            p=scale(p,-1)
        if all(dot(p,f)>=0 for f in walls):
            vs.add(p)
    return basic(vs,walls)


def basic(vs,walls):
    if len(vs)<4:
        return None
    ordered=tuple(sorted(vs))
    if not any(dot(cross(ordered[0],ordered[1],u),v)
               for u,v in combinations(ordered[2:],2)):
        return None
    return ordered,tuple(w for w in walls if sum(dot(w,v)==0 for v in ordered)>=3)


def bisect(poly,wall):
    vs,ws=poly
    wall=tidy(wall)
    lft,mid,rgt=({v for v in vs if (dot(wall,v)>0)-(dot(wall,v)<0)==sgn}
                 for sgn in (1,0,-1))
    if not rgt:
        return poly,None
    if not lft:
        return None,poly
    # Intersect precisely the edges crossing the plane.
    for p,q in product(lft,rgt):
        if sum(dot(w,p)==dot(w,q)==0 for w in ws)>=2:
            y=tidy(diff(scale(q,dot(wall,p)),scale(p,dot(wall,q))))
            mid.add(y)
    return (basic(lft|mid,ws+(wall,)),basic(rgt|mid,ws+(scale(wall,-1),)))


def split(w,a,b):
    return b if a is None else a if b is None else ('split',tidy(w),a,b)


def det(v):
    a,b,c,d=v
    return abs(sum((-1)**i*a[i]*minor(b[:i]+b[i+1:],c[:i]+c[i+1:],d[:i]+d[i+1:]) for i in range(4)))


def vol(v):
    d=6
    for p in v:d*=sum(p)
    return Q(det(v),d)


def dom(code):
    lo,hi=[],[]
    for j,m in enumerate(map(int,code)):
        lo+=[CUT[j]]*m
        hi+=[CUT[j+1]]*m
    assert len(lo)==4
    return [diff(scale(a,100000),scale(ONES,p)) for a,p in zip(AXES,lo)]+[
            diff(scale(ONES,q),scale(a,100000)) for a,q in zip(AXES,hi)]+[
            diff(b,a) for a,b in zip(AXES,AXES[1:])]


def penalty(code):
    i,j,k,l,_=map(int,code)
    v=i+j
    return max(0,-(4+(i==0)-3*v-2*k-l+comb(v,2)+i*k+(v-1)*(i>0)))


GROUPS=[AXES[3]]+[tuple(int(i in p) for i in range(4)) for p in combinations(range(3),2)]
LEFT=[diff(scale(w,48),scale(ONES,17)) for w in GROUPS]
RIGHT=[diff(scale(ONES,31),scale(w,80)) for w in GROUPS]


def reference(vs):
    # Find a linear upper bound on the geometric mean by the
    # arithmetic mean. Its four multipliers need only be positive.
    center=[sum(Q(vi[j],sum(vi)) for vi in vs)/4 for j in range(4)]
    weights=[int(20000/t) for t in center]
    cap=max(Q(dot(weights,v),sum(v)) for v in vs)
    den=4**4
    for a in weights:den*=a
    return weights,cap**4/den


def pack(vs,i):
    weights,bound=reference(vs)
    avg=sum(Q(min(dot(v,LEFT[i]),dot(v,RIGHT[i])),sum(v)) for v in vs)/4
    assert avg>0
    amount=vol(vs)*avg*Q(131,2000)/bound
    return ('simplex',i,tuple(weights),tuple(vs),int(UNITS*amount))


def tri(poly,i):
    vs,ws=poly
    if len(vs)==4:
        return pack(vs,i)
    dirs={}
    for u,v,w in combinations(vs,3):
        p=cross(u,v,w)
        if p==ZERO:continue
        left=sum(dot(p,t)>0 for t in vs)
        right=sum(dot(p,t)<0 for t in vs)
        if min(left,right):
            dirs[p]=(left+right,max(left,right),max(map(abs,p)))
    options=[]
    for k in sorted(dirs,key=dirs.get):
        l,r=bisect(poly,k)
        score=(max(len(l[0]),len(r[0])),len(l[0])+len(r[0]))
        options.append((score,k,l,r))
        if sum(map(lambda p:len(p[0]),(l,r))) <= len(vs)+3:break
    ((top,_),wall,l,r)=min(options)
    assert top<=len(vs), (len(vs),top)
    return split(wall,tri(l,i),tri(r,i))


def winner(poly,index=0,best=-1,price=ZERO):
    if not poly:
        return None
    if index==len(LEFT):
        return None if best<0 else tri(poly,best)
    low,high=LEFT[index],RIGHT[index]
    a,b=diff(low,price),diff(high,price)
    if any(max(dot(row,p) for p in poly[0])<=0 for row in [a,b]):
        return winner(poly,index+1,best,price)
    yes,no=bisect(poly,a)
    both,only=bisect(yes,b)
    if not both:
        return winner(poly,index+1,best,price)
    v,u=bisect(both,diff(high,low))
    win=split(diff(high,low),winner(v,index+1,index,low),winner(u,index+1,index,high))
    return split(a,split(b,win,winner(only,index+1,best,price)),winner(no,index+1,best,price))


def leaves(t):
    if t[0]=='simplex':
        yield t
    else:
        yield from leaves(t[2])
        yield from leaves(t[3])


def stats():
    total=0
    for code in PATTERNS:
        t=winner(start(dom(code)))
        xs=list(leaves(t))
        val=sum(z[-1] for z in xs)*penalty(code)
        total+=val
        print(code,penalty(code),len(xs),val,max(max(map(sum,s[3])) for s in xs))
    print('total',total,total/UNITS)



def row(p):
    return '⟨'+','.join(map(str,p))+'⟩'


def render(tree):
    if tree[0]=='split':
        return '(.split '+row(tree[1])+'\n'+render(tree[2])+'\n'+render(tree[3])+')'
    _,i,w,pts,amount=tree
    L=lcm(*map(sum,pts))
    cap=max(Q(dot(w,v),sum(v)) for v in pts)
    fields=[str(L),str(i),row(scale(w,cap.denominator)),str(cap.numerator)]
    fields.extend(row(scale(v,L//sum(v))) for v in pts)
    return '(.leaf ⟨'+','.join(fields+[str(amount)])+'⟩)'


def emit(out):
    out.mkdir(parents=True,exist_ok=True)
    names=[]
    for code in PATTERNS:
        tree=winner(start(dom(code)))
        label=[i for i,k in enumerate(code[:-1]) for _ in range(int(k))]
        txt=f"""import GroupData

namespace Calculator.GroupPrice
set_option maxHeartbeats 30000000
set_option maxRecDepth 24000

def tag{code} : Tag := {row(label)}
def tree{code} : Tree :=
{render(tree)}

theorem valid{code} :
    tree{code}.check tag{code} = true ∧
    tree{code}.count = {sum(1 for _ in leaves(tree))} ∧
    tree{code}.amount * tag{code}.mult = {sum(t[4] for t in leaves(tree))*penalty(code)} := by
  decide +kernel
#print axioms valid{code}

end Calculator.GroupPrice
"""
        names.append('Group'+code)
        (out/(names[-1]+'.lean')).write_text(txt)
    print(' '.join(names))


if __name__=='__main__':
    if len(sys.argv)==2:
        emit(Path(sys.argv[1]))
    else:
        stats()
