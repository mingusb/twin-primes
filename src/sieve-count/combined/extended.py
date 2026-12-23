"""A finer known-factor price table, including 3<r/w<=5."""
from fractions import Fraction as F
from slots import Jensen, sweep, uncovered, w,r,split, gn,endpoint


def setup():
    larger=uncovered(5)
    parts=[(uncovered(),Jensen)]
    for j in (4,5):
        ps=[]
        for P in larger:
            p,_=split(P,j*w-r)
            p,_=split(p,r-(j-1)*w)
            if p:ps.append(p)
        a,b=gn.tangent(F(j-1),F(j))
        def measure(T,d,a=a,b=b):
            return gn.weighted_jensen(T,d,a,b)//gn.unit
        parts.append((ps,measure))
    return parts


def row(low,high,parts):
    out=[low,high]
    for ps,measure in parts:
        result=sweep(low,high,ps,measure)
        out.append(result[5])
    total=sum(F(x) for x in out[2:])
    return out+[endpoint(total),endpoint(F('3.246034')-total,False)]


def main():
    if not __debug__:raise RuntimeError('Enable assertions')
    parts=setup()
    print('n1000_min,n1000_max,gain_1_to_3,gain_3_to_4,gain_4_to_5,gain,K200',flush=True)
    for n in range(80,350,5):
        print(*row(n,n+5,parts),sep=',',flush=True)


if __name__=='__main__':
    main()
