"""Compare the two-filter browser implementation with independent linear constraints."""
from fractions import Fraction
import json
from pathlib import Path
import random
import subprocess

from z3 import RealVal, Reals, SolverFor, sat, unsat

ROOT = Path(__file__).resolve().parents[1]
rng = random.Random(364061)
cases = [[{},{}], [{'f':'0.79'},{}], [{},{'s':'1/8'}],
         [{'f':'31889/39890'},{}], [{'s':'-.2'},{}],
         [{'h':'1','f':'0','n':'1','d':'0'},{'h':'.1','s':'0'}]]

def values(mask):
    a = {'h': str(Fraction(rng.randint(1,250),100)),
         'd': str(Fraction(rng.randint(0,250),100))}
    for j,k in enumerate('fsw'):
        if mask & (1<<j):
            a[k] = str(Fraction(rng.randint(0 if j==0 else -100,100),10 if j==2 else 100))
    return a

for i in range(640):
    a,b = values(i),values(i>>3)
    a['n']=str(Fraction(rng.randint(0,110),100))
    cases.append([a,b])

code = """
for(const name of ['data','engine','solver','scenario','research','joint'])require('./docs/'+name+'.js');
const inputs=JSON.parse(require('node:fs').readFileSync(0));
const js=inputs.map(([a,b])=>TwinJoint.solve(a,b));
console.log(JSON.stringify(js,(k,v)=>v instanceof Twin.Q?String(v):v));
"""
out=json.loads(subprocess.check_output(['node','-e',code],cwd=ROOT,input=json.dumps(cases).encode()))
T,N,Da,Db,Fa,Fb=Reals('T N Da Db Fa Fb')
wins=0
for args,z in zip(cases,out):
    lp=SolverFor('QF_LRA')
    lp.add(T>=0,N>=0,Da>=Db,Db>=0,Fa>=Fb,Fb>=0)
    witness=[]
    for key,D,F in [('A',Da,Fa),('B',Db,Fb)]:
        v=z['values'][key]
        h,d,n,f,s,w=[RealVal(v[k]) if v[k]!=None else None for k in 'hdnfsw']
        U=T+N+F+D
        lp.add(U>=h,D<=d,N<=n)
        if f is not None: lp.add(F<=f*(T+N+F))
        if s is not None: lp.add(N+F-D-T<=s*U)
        if w is not None: lp.add(-9*T+3*(N+F)-D<=w)
        for var,k in [(D,'D'),(F,'F'),(U,'U'),(T,'T'),(N,'N')]:
            witness.append(var==RealVal(z['table'][key][k]))
    best=RealVal(z['minimum'])
    lp.push()
    lp.add(*witness,T==best)
    assert lp.check()==sat,(args,z)
    lp.pop()
    lp.push()
    lp.add(T<best)
    assert lp.check()==unsat,(args,z)
    lp.pop()
    lp.add(T<=RealVal(z['cap']))
    assert (lp.check()==unsat)==(z['status']=='contradiction'),(args,z)
    wins += Fraction(z['gain'])>0
assert Fraction(out[1]['gain'])==Fraction(3759,10**6)
assert Fraction(out[2]['minimum'])==Fraction(113,160000)
assert out[3]['status']=='allows-zero'
print('PASS',len(out),'nested optima, witnesses and E20 checks.',wins,'strict gains in synthetic tests.')
