"""Check the calculator against independently encoded exact linear constraints."""
import json
from fractions import Fraction as Q
from pathlib import Path
import random
import subprocess

from z3 import RealVal, Real, SolverFor, sat, unsat

ROOT = Path(__file__).resolve().parents[1]
rng = random.Random(711319)
cases = []
for mask in range(512):
    # A, B, C all have independent f, s, w fields. Optional M adds
    # one more pair of count bounds, between A and B.
    case = []
    for k in range(3):
        x = {'h': str(Q(rng.randint(1,200),100)), 'd': str(Q(rng.randint(0,200),100))}
        for j, name in enumerate('fsw'):
            if mask & (1 << (3*k+j)):
                x[name] = str(Q(rng.randint(0 if j==0 else -100,100),10 if j==2 else 100))
        case.append(x)
    case[0]['n'] = str(Q(rng.randint(0,50),100))
    if mask % 2:
        case.insert(1, {'h':'0.856127118','d':str(Q(rng.randint(366945867,378761330),10**9))})
    cases.append(case)
for j in [1,2,3,4,5,8,19]:
    for i in range(12):
        a = [dict(h=str(Q(rng.randint(1,100),100)),d=str(Q(rng.randint(0,100),100)),
                  f=str(rng.choice([0,1,Q(3,5)])),s=str(rng.choice([-1,0,1])),
                  w=str(Q(rng.randint(-50,50),10))) for _ in range(j)]
        a[0]['n'] = str(Q(rng.randint(0,10),10))
        cases.append(a)
for key,value in [('f','4/5'),('s','1/5'),('w','7/5')]:
    for delta in [-1,0,1]:
        cases.append([dict(h='1',d='2/5',n='3/25',**{key:str(Q(value)+Q(delta,10**70))})])
code = """
require('./calculator/grid.cjs');
const rows=JSON.parse(require('node:fs').readFileSync(0));
const out=rows.map(a=>{
  const v=a.map(TwinResearch.read), x=TwinJoint.chain(v,v[0].n,Twin.q(20));
  return String(x.minimum);
});
console.log(JSON.stringify(out));
"""
values=json.loads(subprocess.check_output(['node','-e',code],input=json.dumps(cases),text=True,cwd=ROOT))
for k, (rows,v) in enumerate(zip(cases,values,strict=True)):
    solver = SolverFor('QF_LRA')
    T,N = Real('T'),Real('N')
    solver.add(T>=0,N>=0,N<=RealVal(rows[0]['n']))
    for i,r in enumerate(rows):
        D,F = Real(f'D{i}'),Real(f'F{i}')
        U = T+N+D+F
        solver.add(F>=0,D>=0,D<=RealVal(r['d']),U>=RealVal(r['h']))
        if i:
            solver.add(F<=Real(f'F{i-1}'),D<=Real(f'D{i-1}'))
        if 'f' in r:
            solver.add(F<=RealVal(r['f'])*(N+T+F))
        if 's' in r:
            solver.add(F+N-D-T<=RealVal(r['s'])*U)
        if 'w' in r:
            solver.add(-9*T+3*(F+N)-D<=RealVal(r['w']))
    solver.push()
    solver.add(T==RealVal(v))
    assert solver.check()==sat, (k,rows,v)
    solver.pop()
    solver.add(T<RealVal(v))
    assert solver.check()==unsat, (k,rows,v)
print(f'PASS · 512 optional-test masks · {len(cases)} exact optima · 1 to 19 filters · near ties at 1e-70')
