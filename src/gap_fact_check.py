"""Gap-186 test of the existing registry. Arithmetic certificates only.
No assertion that the two endpoints of an infinite progression are both prime.
"""
from pathlib import Path
from math import gcd, prod, isqrt
from collections import Counter
from gap_admissibility import published, admissible, primes, witness, primes_up_to
from fact_registry import registry
import measurements as m
import numpy as np

root=Path(__file__).resolve().parent
facts=registry((root/'facts.toml').read_text())
assert len(facts)==256 and any(f.test=='small' for f in facts)
ds=[x.args[0] for x in facts if x.test=='divisor']
assert len(ds)==48
H,_=witness(182,39)
assert H and H[-1]==182 and admissible(H)

def cover():
    # One residue of the shift per prime. Avoid dividing either endpoint.
    missing=set(range(1,186))
    base,step=0,1
    for q in primes(23)+ds:
        options=[(sum((j+r)%q==0 for j in missing),r)
                 for r in range(1,q) if (186+r)%q]
        _,r=max(options)
        base+=step*((r-base)*pow(step,-1,q)%q)
        step*=q
        missing={j for j in missing if (base+j)%q}
    assert not missing and gcd(base*(base+186),step)==1
    assert step==prod(primes(ds[-1])) and base>ds[-1]**3
    for j in range(1,186):
        row=m.Observation(base+j,False)
        q=next(q for q in primes(ds[-1]) if row.n%q==0)
        assert step%q==0 and row.n>=q**3
        if q in ds: assert m.test_divisor(row,q)
        else: assert m.test_small(row)
    print('All 185 interiors rejected, endpoints coprime to modulus.')
    print('shift',base,'+',step,'* t for integers t >= 0')

def independent(width,desired):
    # No endpoint fixed. All subsets in a parity class translate into this grid.
    def rec(s):
        if len(s)<desired:return False
        for q in primes(desired)[1:]:
            if len({x%q for x in s})<q:continue
            return any(rec([v for v in s if v%q!=j]) for j in range(q))
        return True
    return rec(list(range(0,width+1,2)))

def run():
    cover()
    for k,w in [(40,186),(39,182)]:
        assert not independent(w-2,k) and independent(w,k)
        print('minimum diameter',k,w)
    # Count consecutive primes by the left endpoint including the next
    # prime beyond the upper end of each interval.
    flags=primes_up_to(80_001_000)
    p=np.flatnonzero(np.frombuffer(flags,dtype=np.uint8))
    assert p[-1]>80_000_000
    gaps=np.diff(p)
    for x,nt in [(10_000_000,48427),(20_000_000,89346),(40_000_000,164697)]:
        i,j=p.searchsorted([x,2*x],side='right')
        a=gaps[i:j]
        assert (a==2).sum()==nt
        print('X, all, twins, <=184, <=186, =186',x,len(a),nt,(a<=184).sum(),(a<=186).sum(),(a==186).sum())
    def next186():
        lo=80_000_000
        while True:
            hi=lo+5_000_000
            sl=bytearray([1])*(hi-lo+187)
            for q in primes(isqrt(hi+186)):
                k=(-lo)%q
                sl[k::q]=bytes((len(sl)-1-k)//q+1)
            good=np.flatnonzero(np.frombuffer(sl,dtype=np.uint8))
            idx=np.flatnonzero(np.diff(good)==186)
            if idx.size:return lo+int(good[idx[0]]),sl,lo
            lo=hi
    start,segment,origin=next186()
    print('real gap:',start,start+186,flush=True)
    assert all((not any(n%d==0 for d in range(2,isqrt(n)+1)))==(n in [start,start+186]) for n in range(start,start+187))
    # Run each declared observation directly. Complete the prime test
    # with the proven extra Fermat bases. Verify against the independent sieve.
    def row(n):
        d=next((d for d in range(2,isqrt(n)+1) if n%d==0),n)
        return m.Observation(n,d**200>=n**99)
    top=start+186
    b=next(i for i in range(1,1000) if i**400>=top**101)
    for h in [published,H,tuple(range(187))]:
        hits=[]
        for j in h:
            ob=row(start+j)
            answers=[getattr(m,'test_'+f.test)(ob,*f.args) for f in facts]
            assert len(answers)==256
            passed=(ob.strict and not m.test_square(ob) and
                    all(ob.n%a!=0 and m.test_fermat(ob,a) for a in primes(b)))
            assert passed==bool(segment[ob.n-origin])
            if passed:hits.append(j)
        print('shift, size, passing offsets',start,len(h),hits)
        assert hits==([0] if len(h)==39 else [0,186])
    # Check the unweighted tally on the original windows by both direct
    # indexed flags at each offset and telescoping endpoint adjustments.
    for x in (10_000_000,20_000_000,40_000_000):
        count=int(p.searchsorted(2*x,'right')-p.searchsorted(x,'right'))
        total=sum(count + sum(flags[2*x+1:2*x+h+1])-sum(flags[x+1:x+h+1]) for h in H)
        z=np.frombuffer(flags,dtype=np.uint8)
        assert total==sum(int(z[x+1+h:2*x+h+1].sum()) for h in H)
        print('X, hits on 39, unweighted surplus',x,total,total-x)
    print('All checks passed')
if __name__=='__main__':run()

