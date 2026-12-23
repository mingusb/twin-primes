"""Split the signed Buchstab corrections according to the prefix multiplicities."""
import baseline as b
import gain as g
from fractions import Fraction as Q
from poly import split, det, triang
import json,sys

unit=100000
def regions(m,alpha,beta):
    parts=[(p,()) for p in m.cells()]
    for x,s in [(m.t,alpha),(m.t,beta),(m.u,alpha),(m.u,beta),(m.v,alpha)]:
        todo=[]
        for p,code in parts:
            lo,hi=split(p,s*m.one-unit*x)
            if lo:todo.append((lo,code+(1,)))
            if hi:todo.append((hi,code+(0,)))
        parts=todo
    for p,(ta,tb,ua,ub,va) in parts:
        # F(a), F(b), -f(a) with t in [a,c], F(a) after two factors,
        # F(u) with a <= u <= b and t inside or outside [a,b].
        vector=(ta,tb,(1-ta)*ua,(1-ua)*va,(1-ua)*tb,(1-ua)*ub*(1-tb))
        if any(vector):yield p,vector

def loss(a,c,n=32,k=11,grid=2**15):
    B=b.tables(grid,k,n)
    tail=b.tail(B,n,k)
    parts=list(regions(b,a,c))
    print("loss cells",len(parts),flush=True)
    total=[0]*6
    count=0
    for j in range(2*n+1,k*n+1):
        left=b.up(B[j-1][1]*n*n,(j-1)**2)
        right=b.up(B[j][1]*n*n,j**2)
        todo=[]
        for P,key in parts:
            lo,hi=split(P,j*b.v-n*b.r)
            if hi:todo.append((hi,key))
            if lo:
                for T in triang(lo):
                    D=det(T)
                    if not D:continue
                    term=b.evaluate(T,D,j,n,left,right)
                    for i,v in enumerate(key):total[i]+=v*term
                    count+=1
        parts=todo
        if j%n==0:print("loss",j//n,count,tuple(x//10**10 for x in total),flush=True)
    return [tail+Q(z,b.roundscale) for z in total]

def saving(a,c,n=8,depth=4):
    parts=list(regions(g,a,c))
    print("gain cells",len(parts),flush=True)
    total=[0]*6
    count=0
    for j in range(3*n,5*n+1):
        A,B=g.tangent(Q(j-1,n),Q(j,n))
        todo=[]
        for P,key in parts:
            lo,hi=split(P,j*g.w-n*g.r)
            if hi:todo.append((hi,key))
            if not lo:continue
            for T in triang(lo):
                d=det(T)
                if d:
                    term=g.unit*g.refine(T,d,depth) if j==3*n else g.weighted_jensen(T,d,A,B)
                    for i,v in enumerate(key):total[i]+=v*term
                    count+=1
        parts=todo
        if (j-3*n) % max(n//2,1)==0:print("gain",j,n,count,tuple(x//10**20 for x in total),flush=True)
    assert not parts
    return [Q(z,g.scale*g.unit) for z in total]

if __name__=='__main__':
    if not __debug__:raise RuntimeError
    name=sys.argv[1]
    pars=list(map(int,sys.argv[2:]))
    assert len(pars)>=2 and 10000<=pars[0]<pars[1]<20000
    v=dict(loss=loss,saving=saving)[name](*pars)
    print(json.dumps(dict(parameters=pars,bounds=list(map(str,v)))))
