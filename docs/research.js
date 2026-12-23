/* The signed and unsigned ledgers share ONE interval. All LP comparisons
   are over the rationals. Source recommendations never supply a constraint. */
(() => {
'use strict';
const {q}=Twin;
const zero=q(0),one=q(1);
const inputs=['h','d','n','f','s','w'];
const presets={
  standard:{h:'0.879',d:'0.590',n:'0.08001'},
  proposal:{h:'1.07255',d:'0.50062',n:'0.08001'}
};
function read(input={}) {
  TwinScenario.only(input,inputs);
  const out={};
  for(const k of inputs){
    if(input[k]==null||input[k]===''){
      out[k]=presets.standard[k]!=null?q(presets.standard[k]):null;
      continue;
    }
    const raw=String(input[k]).trim().replace(/^−/,'-');
    if(raw.length>200||!/^[-]?(?:\d+(?:\.\d*)?|\.\d+)(?:\/[1-9]\d*)?$/.test(raw))
      throw Error('Use a decimal or a fraction for '+k.toUpperCase()+'.');
    const x=q(raw);
    if(k==='h'&&x.cmp(0)<=0)throw Error('The survivor floor must be positive.');
    if(['n','d'].includes(k)&&x.cmp(0)<0)throw Error('A count ceiling cannot be negative.');
    if(k==='f'&&(x.cmp(0)<0||x.cmp(1)>0))throw Error('Use a share of 0 to 1 for F/P.');
    if(k==='s'&&(x.cmp(-1)<0||x.cmp(1)>0))throw Error('Use a signed share from −1 to 1.');
    out[k]=x;
  }
  return out;
}
const max=(...xs)=>xs.reduce((x,y)=>x.max(y),zero);
function amounts({h,d,n,f,s,w}){
  // Missing shares use the tautological upper bound 1. Missing moments
  // introduce no constraint. Each term is a theorem of Strategy.lean.
  const b=one.sub(f??one),e=one.sub(s??one);
  return {
    nonneg:zero,
    far:b.mul(h.sub(d)).sub(n),
    sign:e.mul(h).div(2).sub(d),
    moment:w==null?null:h.mul(3).sub(d.mul(4)).sub(w).div(12),
    farMoment:w==null?null:b.mul(zero.sub(w).sub(d)).sub(n).div(one.add(b.mul(8))),
    signMoment:w==null?null:zero.sub(e.mul(w)).sub(d.mul(2)).div(q(2).add(e.mul(8))),
    momentLimit:w==null?null:zero.sub(w).sub(d).div(9)
  };
}
function solve(input={},ceiling=Twin.run().cap) {
  const v=read(input),{h,d,n,f,s,w}=v;
  const terms=amounts(v);
  const T=max(...Object.values(terms).filter(x=>x!=null));
  // For z=−w−d, the two mixed terms never exceed max(0,z/9).
  // Retain their values for checking, but report the smallest tests that work.
  const tight=['far','sign','moment','momentLimit'].filter(k=>terms[k]!=null&&!terms[k].cmp(T));
  if(tight.includes('moment')&&tight.includes('momentLimit'))tight.splice(tight.indexOf('moment'),1);
  // A matching optimum for the abstract count problem. Its existence
  // proves that these constraints alone cannot force a larger T.
  const U=max(h,T,w==null?zero:zero.sub(w).sub(T.mul(8)));
  const D=d.min(U.sub(T)),P=U.sub(D);
  const N=max(one.sub(f??one).mul(P).sub(T)), F=P.sub(T).sub(N);
  const S=U.sub(D.mul(2)).sub(T.mul(2));
  const W=U.mul(3).sub(D.mul(4)).sub(T.mul(12));
  const ok=U.cmp(h)>=0&&D.cmp(d)<=0&&N.cmp(n)<=0&&F.cmp((f??one).mul(P))<=0&&
    S.cmp((s??one).mul(U))<=0&&(w==null||W.cmp(w)<=0)&&
    [F,D,N,T,P].every(x=>x.cmp(0)>=0)&&!T.add(F).add(N).add(D).cmp(U);
  if(!ok)throw Error('Internal count check failed. No conclusion was produced.');
  const cap=q(ceiling).mul(2);
  const status=T.cmp(cap)>0?'contradiction':T.cmp(0)>0?'positive':'allows-zero';
  const floor=h.sub(d);
  // Strict solo thresholds derived with all the other optional tests off.
  const targets={
    f:floor.cmp(0)>0?one.sub(n.div(floor)):null,
    s:one.sub(d.mul(2).div(h)),
    w:h.max(d).mul(3).sub(d.mul(4))
  };
  const improve={
    f:floor.cmp(0)>0?one.sub(n.add(T).div(floor)):null,
    s:one.sub(d.add(T).mul(2).div(h)),
    w:h.mul(3).sub(d.mul(4)).sub(T.mul(12)).max(d.mul(-1).sub(T.mul(9)))
  };
  const need={
    hFar:f!=null&&f.cmp(1)<0?d.add(n.div(one.sub(f))):null,
    hSign:s!=null&&s.cmp(1)<0?d.mul(2).div(one.sub(s)):null,
    hWeight:w!=null?(w.cmp(d.mul(-1))<0?zero:w.add(d.mul(4)).div(3)):null,
    dFar:f!=null&&f.cmp(1)<0?h.sub(n.div(one.sub(f))):null,
    dSign:s!=null?h.mul(one.sub(s)).div(2):null,
    dWeight:w!=null?h.mul(3).sub(w).div(4).max(w.mul(-1)):null,
    nFar:f!=null?one.sub(f).mul(floor):null,
    a:T.div(2)
  };
  const cuts=Object.fromEntries(['f','s','w'].map(k=>{
    const trial=v[k],limit=targets[k],floor=k==='f'?zero:k==='s'?q(-1):null;
    const comparison=limit==null||floor!=null&&limit.cmp(floor)<=0?'unavailable':
      trial==null?'unknown':['below','equal','above'][trial.cmp(limit)+1];
    return [k,comparison];
  }));
  const useFar=targets.f&&targets.f.cmp(0)>0;
  const useSign=targets.s.cmp(-1)>0;
  const next=status==='contradiction'?'review':status==='positive'?'verify':
    useFar?'far':useSign?'sign':'supply';
  return {values:v,terms,minimum:T,table:{U,D,N,F,T,P,S,W},tight,status,cap,targets,need,cuts,improve,next};
}
const definitions={
 h:'Lower bound for U/M. U counts prime starts X < p ≤ 2X whose partner p+2 has no prime factor ≤ (2X+2)^(1/4).',
 d:'Upper bound for D/M. D counts survivors with three prime factors, with repetitions.',
 n:'Upper bound for N/M. N counts two-factor survivors with (p+2)^99 ≤ minFac(p+2)^200.',
 f:'Upper bound for F/P. P=U−D. F counts the other two-factor survivors. Enter 0.72 for 72%.',
 s:'Upper bound for S/U. S is the number with even factor count minus the number with odd factor count.',
 w:'Upper bound for W/M. W assigns −9, 3 or −1 to partners with one, two or three prime factors.'
};
const scope='M is the twin forecast at X. All bounds must apply together on arbitrarily late bands. The LP minimizes normalized twin count in real-valued tables, not actual prime data. No missing estimate is assumed proved.';
globalThis.TwinResearch={read,solve,definitions,presets,inputs,scope};
})();
