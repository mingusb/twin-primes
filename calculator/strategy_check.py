"""Cross-check the browser optimization against exact rational linear feasibility."""
import json
from fractions import Fraction
from pathlib import Path
import random
import subprocess
from z3 import Reals, RealVal, SolverFor, sat, unsat

ROOT = Path(__file__).resolve().parents[1]
rng = random.Random(87481)
tests = [{}, {'f':'0.72'}, {'f':'0.72314878892733564013840830449827'},
         {'w':'0.277'}, {'h':'1.07255','d':'.50062','f':'.86'}]
for i in range(432):
    h = Fraction(rng.randint(1,220),100)
    d = Fraction(rng.randint(0,220),100)
    n = Fraction(rng.randrange(101),100)
    v = {'h':str(h),'d':str(d),'n':str(n)}
    for j,k in enumerate(('f','s','w')):
        if i>>j & 1:
            v[k] = str(Fraction(rng.randint(0 if j==0 else -100,100),10 if j==2 else 100))
    tests.append(v)
    if h>d:
        cut = 1-n/(h-d)
        if 0<=cut<=1:
            tests.append(dict(h=str(h),d=str(d),n=str(n),f=str(cut)))
program = """
for(const name of ['data','engine','solver','scenario','research'])require('./docs/'+name+'.js');
const vs=JSON.parse(require('node:fs').readFileSync(0));
console.log(JSON.stringify(vs.map(v=>TwinResearch.solve(v)),(k,v)=>v instanceof Twin.Q?String(v):v));
"""
out=json.loads(subprocess.check_output(['node','-e',program],cwd=ROOT,input=json.dumps(tests).encode()))
U,D,N,F,T=Reals('U D N F T')
for args,z in zip(tests,out):
    h,d,n,f,s,w=[RealVal(z['values'][k]) if z['values'][k] is not None else None for k in 'hdnfsw']
    # Independent constraints, without the formulas used by the browser.
    lp=SolverFor('QF_LRA')
    lp.add(U>=h,D>=0,D<=d,N>=0,N<=n,F>=0,T>=0,U==D+N+F+T)
    if f is not None: lp.add(F<=f*(N+F+T))
    if s is not None: lp.add(N+F-D-T<=s*U)
    if w is not None: lp.add(-9*T+3*(N+F)-D<=w)
    lp.push()
    for var in U,D,N,F,T:
        lp.add(var==RealVal(z['table'][str(var)]))
    lp.add(T==RealVal(z['minimum']))
    assert lp.check()==sat,(args,z)
    lp.pop()
    lp.push()
    lp.add(T<RealVal(z['minimum']))
    assert lp.check()==unsat,(args,z)
    lp.pop()
    lp.add(T<=RealVal(z['cap']))
    assert (lp.check()==unsat)==(z['status']=='contradiction'),(args,z)
print('PASS',len(tests),'exact LP witnesses, minima and E20 consistency checks')
