"""Measure the value of one extra prime divisor after examining a failed interval."""
from sieve_misses import inspect
from sieve_benchmark import factors
from sieve_mine import ROOT,load,evaluate
from math import isqrt
import sys
import json

def run(ds, end=1000, replay=True):
    assert len(ds)==len(set(ds)) and all(len(factors(d))==1 and d>7 for d in ds)
    tests = [2,3,5,7]
    menus = [tests]+[tests+[d] for d in ds]
    fac = {n:factors(n) for n in range(2,2*end+3)}
    def prime(n): return len(fac[n])==1
    passed = [{n: all(n==d or n%d for d in menu) for n in fac} for menu in menus]
    rows=[]
    for x in range(3,end+1):
        ns = [p+2 for p in range(x+1,2*x+1) if prime(p) and len(fac[p+2])<=2]
        twins = sum(prime(n) for n in ns)
        cases = [(r,q*r-2) for q in range(2,isqrt(2*x+2)+1) if prime(q)
                 for r in range(max(q,(x+2)//q+1),(2*x+2)//q+1)
                 if passed[0][r] and passed[0][q*r-2]]
        totals = [sum(ok[r] and ok[u] for r,u in cases) for ok in passed]
        assert all(len(ns)-twins<=v<=totals[0] for v in totals)
        rows.append(dict(X=x, pool=len(ns), twins=twins, upper=totals))
    print('X=197',rows[194])
    for i,menu in enumerate(menus):
        print(menu,[sum(row['pool']>row['upper'][i] for row in rows if a<=row['X']<=b) for a,b in [(3,196),(197,197),(198,end),(3,end)]])
    if replay:
        cat=ROOT/'sieves-six.toml'
        cat.write_text(''.join('[[method]]\nname = "Tests '+','.join(map(str,menu))+'"\nsource = "SieveExchange.counted and SieveKit.divisor"\nkind = "divisors"\nmodule = "SieveExchange"\nentry = "SieveExchange.counted"\nargs = '+str(menu)+'\n' for menu in menus))
        data=evaluate(load([cat]),list(range(3,end+1)))
        for a,b in zip(rows,data,strict=True):
            assert a['X']==b['X'] and a['pool']==b['pool'] and a['upper']==list(b['upper_by_method'].values())
        (ROOT/'.fact-cache'/'sieve-six.json').write_text(json.dumps(rows))
        print('Lean matches direct enumeration for', len(rows), 'windows and',len(menus),'menus')
if __name__=='__main__':
    assert __debug__
    run([int(k) for k in sys.argv[1:]])
