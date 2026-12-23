"""Bound the twofold credit at the actual fourth-prefix level by a cumulative step table."""
from fractions import Fraction as F
import qfour as q
from poly import level,basis,union,split,triang,det,initial,partition,q3,V
from certify import table,endpoint,K

t,u,v,w,one=basis(4)
h=t+u+v


def raised(index,y):
    rem=[]
    S=w
    for j,x in enumerate((t,u,v)):
        if (index>>j)&1:S+=x
        else:rem.append(x)
    tests=level(S,y,one)
    partial=S
    for x in rem:
        tests+=level(S,partial+2*x,one)
        partial+=x
    return tests


def base():
    pts=[V((*([21]*i),*([0]*(4-i)),100)) for i in range(5)]
    P=initial(pts,[21*one-100*t,t-u,u-v,v-w,w])
    P,_=partition(P,[500*w-one,one-t-4*u])
    return P


def coverage(P,s):
    # y=(h+(1+s)w). Use homogeneous integer tests for level comparisons.
    z=s.denominator
    T,U,W,Y,E=z*t,z*u,z*v,z*w,z*one
    y=T+U+W+Y+s.numerator*w
    _,parts=union([P],q3(T,U,W,y,E))
    conditions=[]
    for index in (1,6,2,3,5):
        rem=[]
        S=Y
        for j,x in enumerate((T,U,W)):
            if (index>>j)&1:S+=x
            else:rem.append(x)
        tests=level(S,y,E)
        partial=S
        for x in rem:
            tests+=level(S,partial+2*x,E)
            partial+=x
        conditions.append(tests)
    _,parts=union(parts,conditions)
    parts,_=union(parts,q3(t,u,v,h+2*v,one))
    return q.weighted(parts,t,u,v,one)


def amount(T,d):
    # Positive interpolation in the projective chart with denominator w.
    # Balance the rows to flatten the reciprocal product.
    m=[list(p[:4])+[p[3]] for p in T]
    assert min(min(row) for row in m)>0
    maxden=max(p[4] for p in T)
    weights=[2**30*maxden//p[4] for p in T]
    for k in range(3):
        sums=[sum(a*b for a,b in zip(weights,col)) for col in zip(*m)]
        M=q.prod(sums)
        if k==2:break
        coeff=[M//v for v in sums]
        weights=[max(1,M//sum(c*z for c,z in zip(coeff,row))) for row in m]
    return q.gn.scale*5**5*d*q.prod(weights)//(24*M)


def compute(rows):
    ps=base()
    total=F(0)
    n=0
    prev=F(0)
    for j,(s,k) in enumerate(rows):
        nextrow=rows[j+1][1]/rows[j+1][0] if j+1<len(rows) else F(0)
        credit=k/s-nextrow
        assert credit>0
        a=0
        for m,P in coverage(ps,s):
            for T in triang(P):
                d=det(T)
                if d:
                    a+=m*amount(T,d)
                    n+=1
        total+=credit*F(a,q.gn.scale)
        if j%10==0 or j==len(rows)-1:
            print('through',s,'simplices',n,'credit >=',endpoint(total),flush=True)
    return total


def run():
    rows=table(2*K)
    head=[(F(i,100),rows[0][1]) for i in range(105,230,5)]
    return compute(head+rows)


if __name__=='__main__':
    if not __debug__:raise RuntimeError('Enable assertions')
    result=run()
    print('Twofold actual level >=',endpoint(result),flush=True)
