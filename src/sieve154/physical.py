"""Evaluate all physical translates with all 98 entries, using the fact bank."""
from weights import frame,read,H34
from tables import SHA, SOURCE
from fact_registry import registry
from pathlib import Path
from collections import Counter
from functools import lru_cache
import argparse, json, subprocess, tempfile, tomllib

root=Path(__file__).resolve().parents[1]
@lru_cache(None)
def bank():
    actions=[]
    for path in sorted(root.glob("sieves*.toml")):
        actions+=tomllib.loads(path.read_text())['method']
    assert {k['kind'] for k in actions}=={'divisors','column','screen'}
    mods=sorted({n for k in actions if k['kind'] in ('divisors','column') for n in k['args']})
    facts=set()
    for path in ['facts','base20','through43','expansion','prime_bank']:
        raw=(root/(path+'.toml')).read_text()
        # Generate precisely the first 10,000 primes locally. No cache/network.
        if path=='prime_bank':
            assert 'primepages:2..104729' in raw
            raw=raw.replace('primepages:','primes:')
        for k in registry(raw):
            facts.add((k.test,k.args))
    base=sorted({a[0] for t,a in facts if t=='fermat'}|{n for k in actions if k['kind']=='screen' for n in k['args']})
    div=sorted({a[0] for t,a in facts if t=='divisor'})
    assert 2 in base and 3 in base and len(base)==10028 and max(base)==104729
    return mods,div,base,dict(methods=len(actions),observations=len(facts),bases=len(base),
                               preliminary_factors=mods,extra_factors=div,
                               types=dict(sorted(Counter(t for t,a in facts).items())))
def series(s):
    return ' '.join(map(str,s))+'\n'
def run(txt,x,exe):
    m,d,b,summary=bank()
    w,y,z,info=frame(txt,x)
    payload=series([x,len(w)])+series(H34)+''.join(series([len(q),*q]) for q in (m,d,b))
    payload+=''.join(series(row) for row in zip(w,y,z,strict=True))
    result=subprocess.run([str(exe)],input=payload,check=True,text=True,capture_output=True)
    lines=result.stdout.splitlines()
    return record(x,info,lines)

def record(x,info,lines):
    assert len(lines)==8
    def fields(line,names,ints):
        items=line.split()
        return {k:(int(v) if i<ints else float(v))
              for i,(k,v) in enumerate(zip(names.split(),items,strict=True))}
    data=fields(lines[0],
        'positive_bump twins close_156 consecutive_156 full_excess signed_excess '
        'consecutive_cost scalar_cost empty_credit full_after_subtraction',4)
    data['count_cap_given_prime_starts']=float(lines[1])
    stages={}
    names=['untested','primes_through_29','extra_cube_divisors','base_2','bases_2_3','all_fermat']
    for stage,(name,line) in enumerate(zip(names,lines[2:],strict=True)):
        z=fields(line,'tier composites blanks both credit end_cap end_minus_credit '
                 'isolated_cap isolated_minus_credit',4)
        assert z.pop('tier')==stage
        if stage<3:
            del z['isolated_cap'],z['isolated_minus_credit']
        stages[name]=z
    assert stages['all_fermat']['composites']==0
    assert stages['all_fermat']['isolated_cap']==data['consecutive_cost']
    return dict(x=x,parameters=info,reference=data,tests=stages)
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('pdf',type=Path)
    p.add_argument('--window',type=int,nargs='+',default=[10**7,2*10**7,4*10**7])
    p.add_argument('--executable',type=Path)
    opt=p.parse_args()
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    txt=read(opt.pdf)
    with tempfile.TemporaryDirectory() as tmp:
        exe=opt.executable
        if exe is None:
            exe=Path(tmp)/'window'
            subprocess.run(['g++','-std=c++17','-O3',str(root/'sieve154/window.cpp'),'-o',str(exe)],check=True)
        bands=[run(txt,x,exe.resolve()) for x in opt.window]
    print(json.dumps(dict(source=SOURCE,sha256=SHA,
        domain='each x < n <= 2x, test arguments through 2x + 156',
        units='costs, caps, credit, excess and differences in ppm of full weight',
        scope='finite experiment, long double arithmetic, interior errors measured independently',
        registry=bank()[-1],bands=bands),indent=2))
