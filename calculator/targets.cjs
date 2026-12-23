// Exact arithmetic tests, independently recomputing the strict inequalities.
'use strict';
const assert=require('node:assert/strict');
for(const file of ['data','engine','solver','scenario'])require('../docs/'+file+'.js');
const {q,F}=Twin,{solve,within}=TwinTargets;
const trial=Twin.run();
const checked=(pins,direct=false)=>{
  const out=solve(pins,trial,direct);
  if(!out.ok){
    for(const release of out.releases) {
      const p={...pins}; for(const k of release)delete p[k];
      assert(solve(p,trial,direct).ok);
    }
    return out;
  }
  const {a,l,c,r,m}=out.value;
  for(const [k,v] of Object.entries(pins))if(!direct||k!=='m')assert(!q(out.value[k]).cmp(v),k);
  assert(c.cmp(0)>0&&r.cmp(0)>0&&a.cmp(0)>=0);
  assert(c.add(F.debitHi()).cmp(l)<=0);
  assert(l.sub(F.debitLo()).sub(a).mul(m).cmp(r)<0);
  assert(out.scales.includes(m));
  for(const k of ['a','l','c','r']){
    assert(out.spans[k].some(x=>within(out.value[k],x)));
    assert(within(out.value[k],out.local[k]));
  }
  if(direct){assert.equal(m,1);assert(r.cmp(c)<0);}
  else {
    assert(m>=2&&m<=16);
    assert(q(m).mul(c).cmp(a.add(r))>0);
    assert(F.needSupply(m,a,r).cmp(c)<0);
    assert(F.needScale(a,c,r).cmp(m)<0);
    assert(F.needCap(m,c,r).cmp(a)>0);
  }
  return out;
};
const base={a:trial.cap,l:trial.amount,c:trial.keep,r:'.34716',m:10};
const ref=checked({});
assert.equal(ref.value.m,10);
assert(!ref.value.r.cmp('.34716'));
assert.equal(checked({r:'0.40'}).value.m,11);
assert(checked({r:'.4',m:10}).value.c.cmp(trial.keep)>0);
assert(!checked({...base,r:trial.head}).ok);
assert(checked({...base,r:trial.head.sub('1e-30')}).ok);
assert(!checked({...base,r:trial.head.add('1e-30')}).ok);
assert(!checked({c:'0.353001359',r:'0.353001359'},true).ok);
assert(checked({c:'0.353001359',r:'0.3530013589999999999999'},true).ok);
assert(!checked({l:'0.90'}).ok);
assert(!checked({a:'0',r:'0'},true).ok);
assert(!checked({a:'.1',c:'1',r:'.5'}).ok);
assert(!checked({c:0}).ok);
for(const simple of [false,true]) {
  assert(!checked({r:0},simple).ok);
  assert(checked({r:'0.00000000000000000000001'},simple).ok);
  assert(!checked({a:'0.5',l:'2',c:'0.3',r:'0.1'},simple).ok);
}
const exactFloor=q('1.5').sub(F.debitLo()).sub('0.5');
assert(!checked({a:'.5',l:'1.5',c:'.3',r:exactFloor},true).ok);
assert(checked({a:'.5',l:'1.5',c:'.3',r:exactFloor.add('1e-25')},true).ok);
assert(!checked({a:'.5',l:'2.5',c:'1.2',r:'1.06483568'},true).ok);
assert(!checked({a:'.5',l:'2.5',c:'1.2',r:'10.6483568',m:10}).ok);
assert(checked({a:'.5',l:'1.5',c:'.3',r:exactFloor},true).precisionLimited);
const long='0.3'+'1'.repeat(49);
const again=TwinScenario.decode(TwinScenario.encode(false,{r:q(long)},Twin.inputs));
assert(checked(again.pins).ok);
assert.equal(String(again.pins.r),String(q(long)));
const impossible=checked({a:base.a,l:base.l,m:9});
assert(!impossible.ok);
assert.deepEqual(impossible.releases.flat().sort(),['a','l','m']);
for(const direct of [true,false]){
  for(let bits=0;bits<32;bits++) {
    const subset=Object.fromEntries(Object.entries(base).filter((_,i)=>bits&(1<<i)));
    assert(checked(subset,direct).ok);
  }
}
for(const x of ['','-.2','NaN','/','1/0','1.2.3','>3','3e99','+','.<b>'])assert.throws(()=>TwinTargets.read('a',x));
for(const x of [1,17,'10.5'])assert.throws(()=>TwinTargets.read('m',x));
for(const direct of [true,false]) {
  const s=TwinScenario.encode(direct,{...base,r:q('1/3')},{...Twin.inputs,stages:3,list:201});
  const t=TwinScenario.decode(s);
  assert.equal(t.direct,direct);assert.equal(t.settings.stages,3);
  assert.equal(t.settings.list,201);assert.equal(String(t.pins.r),'1/3');
}
assert.equal(Twin.run({assume:{c:0}}).multiplier,null);
assert.equal(Twin.run({assume:{c:'0.1'}}).multiplier,null);
assert.throws(()=>TwinScenario.decode('#trial=%7B%22__proto__%22%3A1%7D'));
console.log('PASS · all pin subsets, exact strict endpoints, consistency, joint targets, minimum releases and scenarios');
