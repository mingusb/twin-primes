"""Optional validation of exact projections with Z3. Run from the repository root."""
import json, random, subprocess
from z3 import *
rng=random.Random(12020)
ks=['a','l','c','r']
vec=[]
def extend(p,direct=False):
 vec.append({'pins':p,'method':'direct' if direct else 'window'})
for u in [False,True]:
 for bit in range(32 if not u else 16):
  for values in [['3.1858547324','1.2881656798','.353001359','.33726',10],['0','1.2','2','0',2],['2/7','19/18','1/9','5/18',3],['3.1858547324','1.2881656798','.353001359','35433839567009/105062500000000',10]]:
   extend({k:v for i,(k,v) in enumerate(zip([*ks,'m'],values)) if bit & (1<<i)},u)
 for j in range(120):
  p={k:str(rng.randrange(0,1000000))+'/'+str(rng.randrange(3,1900000)) for k in ks if rng.randrange(3)}
  if not u and rng.randrange(2):p['m']=rng.randrange(2,17)
  extend(p,u)
extend({'a':'0.5','l':'2','c':'0.3','r':'0.1'},True)
for direct in [False,True]:
 extend({'r':'0'},direct)
 extend({'r':'1/1000000000000'},direct)
extend({'a':'0.5','l':'2.5','c':'1.2','r':'1.06483568'},True)
extend({'a':'0.5','l':'2.5','c':'1.2','r':'10.6483568','m':10})
code="""
for(let f of ['data','engine','solver','scenario'])require('./docs/'+f+'.js');
console.log(JSON.stringify(JSON.parse(require('fs').readFileSync(0)).map(t=>TwinScenario.evaluate(t).solution),(k,v)=>v instanceof Twin.Q?String(v):v))
"""
test=json.loads(subprocess.check_output(['node','-e',code],input=json.dumps(vec).encode()))
a,l,c,r,m=Reals('a l c r m')
keys=dict(zip(ks,[a,l,c,r]))
debit=RealVal('0.935164318741556446120617323903')
debitLo=RealVal('0.935164318741556446120617323902')
checked=0
for idx,(o,t) in enumerate(zip(vec,test)):
 direct=o['method']=='direct';p=o['pins']
 integers=[1] if direct else [p['m']] if 'm' in p else range(2,17)
 sys0=[a>=0,l>=0,c>0,r>0,c+debit<=l, *[keys[k]==RealVal(v) for k,v in p.items() if k!='m']]
 def constants(i):
  return And(m==i,i*(l-debitLo-a)<r, r<c if direct else r+a<i*c)
 s=SolverFor('QF_LRA'); s.add(*sys0)
 possible=[]
 for i in integers:
  checked+=1
  s.push();s.add(constants(i))
  if s.check()==sat: possible.append(i)
  s.pop()
 assert possible==t['scales'],(idx,o,t,possible)
 if not possible:continue
 s.add(Or(*[constants(i) for i in integers]))
 s.push()
 for k,h in {**keys,'m':m}.items():s.add(h==RealVal(t['value'][k]))
 assert s.check()==sat,(idx,o,t)
 s.pop()
 for k,h in keys.items():
  spans=t['spans'][k]
  rule=Or(*[And(h>RealVal(b['lo']) if b['left'] else h>=RealVal(b['lo']),True if b['hi']==None else h<RealVal(b['hi']) if b['right'] else h<=RealVal(b['hi'])) for b in spans])
  s.push();s.add(Not(rule));assert s.check()==unsat,(idx,k,spans, o,s.model());s.pop()
  if k in p:continue
  if idx<64 or idx%12==0:
   # Quantifier elimination checks that the reported ranges contain no spurious values.
   allOthers=[v for n,v in keys.items() if n!=k]+[m]
   witness=Exists(allOthers,And(*s.assertions()))
   test2=Solver();test2.add(rule,Not(witness));assert test2.check()==unsat,(o,k,idx,spans)
print('PASS',len(vec),'cases',checked,'multiplier checks, all joint targets, projections and selected quantifier eliminations')
