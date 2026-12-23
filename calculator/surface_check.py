"""Independently check removal of any subset of the eleven numeric inputs.

The model below uses nonnegative counts, actual signs, and two nested sets
of triples and far pairs. It knows none of the 22 derived inequalities.
"""
import json
from pathlib import Path
import subprocess
from z3 import Bool, Implies, Not, RealVal, Reals, SolverFor, sat, unsat

ROOT = Path(__file__).resolve().parents[1]
trials = [
    [{}, {}],
    [dict(f='.79'), {}],
    [dict(f='.8'), dict(h='.707911174',d='.307181752')],
    [{}, dict(s='1/8')],
    [dict(h='1.05',d='.49277',f='.79',n='.065',s='0',w='.24'),
     dict(h='.7079',d='.309',f='.72',s='1/8',w='.18')],
    [dict(h='.08',d='1.1',s='-1',f='2/7',w='-8',n='.12'),
     dict(h='1.3',d='1/2',s='-1',f='.67',w='-1.4')],
    [dict(h='1',d='0',s='-1',f='0',n='0',w='-2'),
     dict(h='1',d='10',s='-1',w='-1')],
    [dict(h='3',d='.52',s='1',n='1/5',f='.61',w='.99'),
     dict(h='1.4',d='1/3',s='-.6',f='1',w='-4.19')],
]
js = """
for(const k of ['data','engine','solver','scenario','research','joint','surface']) require('./docs/'+k+'.js');
const trials=JSON.parse(require('node:fs').readFileSync(0));
const result=trials.map(x=>{const z=TwinJoint.solve(...x);
  return [z.values,TwinSurface.slots,TwinSurface.sweep(z).values.map(String)]});
console.log(JSON.stringify(result,(k,v)=>v instanceof Twin.Q?String(v):v));
"""
results = json.loads(subprocess.check_output(['node','-e',js],cwd=ROOT,input=json.dumps(trials).encode()))
T, N, Fa, Fb, Da, Db = Reals('T N Fa Fb Da Db')
tested = 0
for estimates, keys, expected in results:
    s = SolverFor("QF_LRA")
    s.add(T>=0, N>=0, Fa>=Fb, Fb>=0, Da>=Db, Db>=0)
    markers = {k: Bool(k) for k in keys}
    for side, F, D in [('A', Fa, Da),('B', Fb, Db)]:
        P = T+N+F
        U = P+D
        for name, x in estimates[side].items():
            if x is None:
                continue
            v = RealVal(x)
            k = 'n' if name=='n' else side+name
            claim={'n': N<=v,'f': F<=v*P,'h': U>=v,'d': D<=v,
                   's': F+N-T-D<=v*U,'w': 3*(F+N)-9*T-D<=v}[name]
            s.add(Implies(markers[k],claim))
    assert len(keys)==11 and len(expected)==2048
    cache = {}
    for mask, t in enumerate(expected):
        assumptions = [markers[k] if mask>>i&1 else Not(markers[k]) for i,k in enumerate(keys)]
        if t not in cache:
            count = RealVal(t)
            below, at = Bool(f'low{mask}'), Bool(f'achievable{mask}')
            s.add(Implies(below,T<count),Implies(at,T==count))
            cache[t] = below,at
        below,at=cache[t]
        assert s.check(*assumptions,below)==unsat,(estimates,mask,t,'lower bound',s.model())
        assert s.check(*assumptions,at)==sat,(estimates,mask,t,'attainment')
        tested += 1
print(f'{tested:,} subsets matched the exact optimum, {2*tested:,} independent Z3 checks')
