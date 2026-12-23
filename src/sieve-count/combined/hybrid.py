"""Upper switched costs from a guaranteed full-square distribution exponent d."""
from fractions import Fraction as F
from math import factorial
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
import baseline as bs
import gain as gn
from poly import split,triang,det
from certify import endpoint,logb

DENS=[0,5850,5900,5950,6000,6050,6100,6125,6150,6160,6175,6200,6225,6240,6250]
DS=[F(k,10000) for k in DENS]


def partition_by_d(parts,ell,one):
    out=[]
    for P in parts:
        for i,k in enumerate(DENS[1:]):
            lo,P=split(P,k*one-10000*ell)
            if lo:
                out.append((i,lo))
            if not P:break
        assert not P
    return out


def cumulative(buckets):
    return [sum(buckets[j:]) for j in range(len(buckets))]


def third(n=16,k=10,grid=2**15):
    assert grid%n==0 and k>=8
    B=bs.tables(grid,k,n)
    assert 7*logb(F(2),True)-logb(F(128,100)) < F('4.8')
    # For t<=.2, r>=kv and r>.5-.5t-u-v>=.2-v imply r>.2k/(k+1).
    tail=2*F(B[k*n][1],bs.W)*5*(k+1)/k*F('4.8')**3/6
    ps=partition_by_d(bs.cells(),bs.ell,bs.one)
    print("Rank 3 polytopes",len(ps),"tail <",endpoint(tail,False),flush=True)
    totals=[0]*len(DS)
    count=0
    for j in range(2*n+1,k*n+1):
        left=bs.up(B[j-1][1]*n*n,(j-1)**2)
        right=bs.up(B[j][1]*n*n,j*j)
        todo=[]
        for i,P in ps:
            keep,rest=split(P,j*bs.v-n*bs.r)
            if rest:todo.append((i,rest))
            if keep:
                for T in triang(keep):
                    d=det(T)
                    if d:
                        totals[i]+=bs.evaluate(T,d,j,n,left,right)
                        count+=1
        ps=todo
        if j%n==0:
            print("Rank 3 through",F(j,n),"simplices",count,
                  endpoint(tail+F(sum(totals),bs.roundscale),False),flush=True)
    return [tail+F(x,bs.roundscale) if i<len(DS)-1 else F(0)
            for i,x in enumerate(cumulative(totals))]


def fourth(n=8,depth=2):
    ps=partition_by_d(gn.cells(),gn.ell,gn.one)
    print("Rank 4 polytopes",len(ps),flush=True)
    total=[0]*len(DS)
    count=0
    for j in range(3*n, 5*n+1):
        a,b=gn.tangent(F(j-1,n),F(j,n))
        todo=[]
        for i,P in ps:
            keep,rest=split(P,j*gn.w-n*gn.r)
            if rest:todo.append((i,rest))
            if keep:
                for T in triang(keep):
                    d=det(T)
                    if d:
                        amt=(gn.unit*gn.refine(T,d,depth) if j==3*n else gn.weighted_jensen(T,d,a,b))
                        total[i]+=amt
                        count+=1
        ps=todo
        if j%(n//2)==0:
            print("Rank 4 through",F(j,n),"simplices",count,
                  endpoint(F(sum(total),gn.unit*gn.scale)),flush=True)
    assert not ps
    return [F(v,gn.unit*gn.scale) for v in cumulative(total)]


def extra(d,m=12):
    if d<=F(3,5):
        return F(0)
    z=(5*d-3)/(5*d-1)
    return 2/d*sum(2*z**(2*i+j+2)/((2*i+1)*(2*i+j+2))
                   for i in range(m) for j in range(m))


def report(loss,gain):
    K=F('3.246034')
    assert 2*500*20/F(90*factorial(89))<F(1,10**12)
    base=bs.first_term()+F(2,10**12)
    print('d x10000, rank3 loss up, rank4 gain down, extra down, hybrid up, best up')
    best=K
    for i,d in enumerate(DS):
        improved=base+loss[i]-gain[i]-extra(d)
        best=min(best,improved,2/d if d else K)
        print(DENS[i],endpoint(loss[i],False),endpoint(gain[i]),endpoint(extra(d)),
              endpoint(improved,False),endpoint(best,False),flush=True)


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError("Enable assertions")
    L=third()
    print('loss',[(x.numerator,x.denominator) for x in L],flush=True)
    G=fourth()
    print('gain',[(x.numerator,x.denominator) for x in G],flush=True)
    report(L,G)
