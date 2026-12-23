"""The operational counterpart to FactExact.lean and FactProfiles.lean.

Use only strict, square and the complete prime-base prefix as the proven
prime/composite decision. Extra rules may refine the other four categories.
"""
from hashlib import sha256
from math import isqrt
from bisect import bisect_left
import measurements
from measurements import Observation
from prime_sources import sieve

from fact_registry import Fact, ZERO
from prime_sources import bases_through
from measurements import test_fermat


def root(x):
    if x<1:
        raise ValueError("X must be positive")
    target=(2*x+2)**101
    lo,hi=0,1
    while hi**400<target:
        hi*=2
    while hi-lo>1:
        mid=(lo+hi)//2
        if mid**400>=target:
            hi=mid
        else:
            lo=mid
    return hi


def complete(facts,x):
    """Insert missing observations once. Reuse pre-existing implementations."""
    b=root(x)
    bases,source=bases_through(b)
    old={(f.test,f.args):i for i,f in enumerate(facts)}
    names={f.name for f in facts}
    out=list(facts)
    indices=[]
    provenance=[("test","arguments","name","origin","already_present")]
    for test,args in [("strict",()),("square",()),*(("fermat",(a,)) for a in bases)]:
        key=test,args
        previous=key in old
        if not previous:
            name="proof_"+test+"".join("_"+str(a) for a in args)
            if name in names:
                raise ValueError(f"reserved name {name} is in use")
            deny=(frozenset(),frozenset({0}),frozenset()) if test=="square" else (
                  frozenset(),frozenset(),frozenset({0}))
            old[key]=len(out)
            out.append(Fact(name,test,args,(ZERO,ZERO,ZERO),deny))
            names.add(name)
        j=old[key]
        indices.append(j)
        provenance.append((test," ".join(map(str,args)),out[j].name,source if args else "definition",int(previous)))
    return out,(indices,bases,source,b,provenance)


def classify(columns,info):
    """The decoder uses observation codes only. No access to factor labels."""
    indices,bases,_,_,_=info
    if len(indices)!=len(bases)+2:
        raise ValueError("missing observations")
    values=(columns[j] for j in indices)
    for pattern in zip(*values,strict=True):
        yield pattern[0]==1 and pattern[1]==2 and 2 not in pattern[2:]


def basis_audit(x,rows,truth,columns,info):
    indices,bases,source,b,origin=info
    flags=bytes(classify(columns,info))
    if not (b-1)**400<(2*x+2)**101<=b**400:
        raise ArithmeticError("incorrect integer cutoff")
    if len(flags)!=len(truth) or len(rows)!=len(truth):
        raise ArithmeticError("missing rows")
    alive={i for i,r in enumerate(rows) if r.strict}
    steps=[("rule","remaining","false_positives","false_negatives","newly_removed")]
    twins=truth.count(0)
    def note(name,removed):
        good=sum(truth[i]==0 for i in alive)
        steps.append((name,len(alive),len(alive)-good,twins-good,removed))
    note("strict",len(rows)-len(alive))
    square=columns[indices[1]]
    before=len(alive)
    alive={i for i in alive if square[i]==2}
    note("square",before-len(alive))
    for a,j in zip(bases,indices[2:],strict=True):
        old=len(alive)
        col=columns[j]
        alive={i for i in alive if col[i]!=2}
        note("fermat_"+str(a),old-len(alive))
    if any(bool(y)!=(i in alive) or bool(y)!=(truth[i]==0) for i,y in enumerate(flags)):
        raise ArithmeticError("exact decoder, progressive filter and factor census disagree")
    sb=next((i for i,a in enumerate(bases) if a==2),None)
    both=sum(r.strict and columns[indices[2+sb]][i]==1 for i,r in enumerate(rows)) if sb is not None else 0
    if sb is not None and not (twins<=both<=twins+2*b**3):
        raise ArithmeticError("two-guard count outside its bound")
    key=sha256(",".join(map(str,bases)).encode()).hexdigest()
    report=[("X","b","prime_bases","source","base_values_sha256","strict_and_base2",
             "two_guard_error_cap","exact_selected","direct_census","false_positives","false_negatives"),
            (x,b,len(bases),source,key,both,2*b**3,sum(flags),twins,steps[-1][2],steps[-1][3])]
    types=five_types(x,rows,bases,flags)
    if types!=truth:
        raise ArithmeticError("five-way test disagrees with independent factor census")
    five=[("type","predicted","direct_census","errors")]
    for k,t in enumerate(("prime","close","wide","three","four")):
        five.append((t,types.count(k),truth.count(k),0))
    return {"basis":origin,"basis_steps":steps,"proof":report,"proof_five":five},flags,types


def direct_test(row,bases):
    """Reference control flow, independent of the profile layout."""
    return (row.strict and isqrt(row.n)**2!=row.n and
            all(test_fermat(row,a) is not False for a in bases))



def five_types(x,rows,bases,flags):
    """Evaluate FactFive on the original n and at most two smaller residuals."""
    primes=sieve(isqrt(2*x+2))
    powers=tuple(q**200 for q in primes)
    def strict(m):
        stop=bisect_left(powers,m**99)
        for i in range(stop):
            if m%primes[i]==0:
                return False
        return True
    def read_count(n,steps):
        if direct_test(Observation(n,strict(n)),bases):
            return 1
        if not steps:
            return 2
        d=measurements._small_divisor(n)
        return 2 if d is None else 1+read_count(n//d,steps-1)
    def category(row,accepted):
        if accepted:
            return 0
        if row.strict:
            return 1
        d=measurements._small_divisor(row.n)
        if d is None:
            return 2
        return 1+read_count(row.n//d,1)
    return bytes(category(row,accepted) for row,accepted in zip(rows,flags,strict=True))
