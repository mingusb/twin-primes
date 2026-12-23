"""Replace prime indicators by the proven fact-list decoder in positive sieve sums.
External inputs: Song--Yue arXiv:2612.03693v1, Sec.4 and D.35-36; OpenAI,
Numerical certificate for prime gaps at most 186, (2.33)-(2.35).
Checks the final inequalities given the quoted bounds, not the upstream estimates.
"""
from pathlib import Path
from fractions import Fraction as Q
from math import isqrt
import argparse, re
import measurements as m
from fact_registry import registry
from fact_basis import classify,complete
from gap_admissibility import primes_up_to,admissible,witness,published

root=Path(__file__).resolve().parent
H=(0,6,8,14,18,20,24,30,36,38,44,50,56,60,66,74,78,84,86,90,98,104,108,116,
   120,126,128,134,140,144,146,150,156,164,168,170,174,176)
# D.35 (p0,A,D), D.36 (J,H), integer units as printed.
rows=[
(9116365875675627517,475468015625130,917428246400466,5579662513408078,170031348708),
(9116261647766760386,484332552375600,917420127189632,5579569883098013,167852489662),
(9116216978114910111,488212186836352,917416067584216,5579528713631295,166942785178),
(9116195964633083831,490049707204028,917414037781507,5579509081710748,166814953369),
(9116176681711723122,491828053485566,917413022880153,5579490001289266,166736357104)]
def quotient_checks(tex):
    assert len(H)==38 and admissible(H) and max(H)-min(H)==176
    assert not witness(174,38)[0]
    if tex:
        t=(tex/'40_proof.tex').read_text()
        assert tuple(map(int,re.findall(r'\d+',t.split(r'\begin{gathered}')[1].split(r'\end{gathered}')[0])))==H
        t2=(tex/'94_proof_d.tex').read_text()
        assert all(str(v) in t2 for row in rows for v in row)
    q=[]
    for i,(p,a,d,j,h) in enumerate(rows,1):
        n=p+a+10*j+10000*h
        v=Q(n,10000*d)
        assert v>Q("1.000000059356864")
        q.append(v)
        print("176 case",i,"ratio",f"{float(v):.15f}")
    # Recompute the OpenAI lower endpoint, without running their FLINT engine.
    control=Q(2624989,10**7)*(90248755123-Q(696075110,10**12)*23685317816)/23685317890
    assert control>1+Q(1,50000)
    print("186 control",float(control),"176 minimum",float(min(q)))
    # H is a subset of a suitable 39-set, or take ANY 38 of an admissible 39-set.
    h39=witness(182,39)[0]
    assert len(h39)==39 and admissible(h39[:38])
    # An abstract average near 1 is compatible with zero twin pairs even
    # if all coordinates have identical marginal probability. With probability
    # q-1 use a uniform matching edge; otherwise choose a uniform singleton.
    matching=list(zip(H[:19],H[19:]))
    assert all(b-a>2 for a,b in matching)
    prob=min(q)-1
    assert 0<prob<1 and 2*prob+1-prob==min(q)
    assert all((1-prob)/38+prob*sum(h in e for e in matching)/19==min(q)/38 for h in H)

def detect(values):
    # Use the same 256 rules plus the required complete Fermat prefix.
    fs=registry((root/'facts.toml').read_text())
    assert len(fs)==256
    maxn=max(values)
    complete_fs,info=complete(fs,(maxn+1)//2)
    ps=[i for i,b in enumerate(primes_up_to(isqrt(maxn))) if b]
    obs=[]
    for n in values:
        small=next((p for p in ps if p*p<=n and n%p==0),n)
        obs.append(m.Observation(n,small**200>=n**99))
    codes={True:1,False:2,None:0}
    cols=[]
    for f in complete_fs:
        fn=getattr(m,'test_'+f.test)
        cols.append(bytes(codes[fn(o,*f.args)] for o in obs))
    return dict(zip(values,classify(cols,info),strict=True))

def evaluate(starts,offsets,weights,passed):
    """Exact weights on finite shifts. Positive mass and nonnegative entries required."""
    assert len(starts)==len(weights) and min(weights)>=0 and sum(weights)>0
    hits=[sum(passed[n+h] for h in offsets) for n in starts]
    return Q(sum(w*c for w,c in zip(weights,hits)),sum(weights))

def check_swap():
    starts=list(range(10_000_001,10_001_025,2))
    groups=(H,published,witness(182,39)[0],(0,2))
    values=sorted({n+h for n in starts for hs in groups for h in hs})
    flags=primes_up_to(max(values))
    passed=detect(values)
    assert all(passed[v]==flags[v] for v in values)
    # Pointwise equality implies equality for EVERY set of nonnegative weights.
    # These short finite checks exercise the interface, not the asymptotic limit.
    for hs in groups:
        for weights in [[1]*len(starts),[(i%17)**2 for i in range(len(starts))]]:
            assert evaluate(starts,hs,weights,passed)==evaluate(starts,hs,weights,flags)
    example=next((n,[n+h for h in H if passed[n+h]]) for n in starts
      if sum(passed[n+h] for h in H)==2 and not any(flags[j] and flags[j+2] for j in range(n,n+175)))
    print('finite sample:',len(starts),'translations,',len(values),'distinct values, no mismatches')
    print('two hits with no twin in the entire window:',example)
if __name__=='__main__':
    cli=argparse.ArgumentParser()
    cli.add_argument('--tex',type=Path)
    args=cli.parse_args()
    quotient_checks(args.tex)
    check_swap()

