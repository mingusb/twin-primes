/* Exact two-cutoff relaxation. Prime identities and monotonicity in
   calculator/Nested.lean. All numbers are rational multiples of M. */
(()=>{
'use strict';
const {q}=Twin, {solve,read}=TwinResearch;
const zero=q(0),one=q(1);
const keys=['h','d','f','s','w'];
const proposed={h:'0.7079',d:'0.309'};
function valid(b){
  TwinScenario.only(b,keys);
  for(const [k,v] of Object.entries(b))
    if(v==null||typeof v!=='string'||!v.trim())throw Error('Enter a number for '+k.toUpperCase()+' or omit it.');
  read({...proposed,...b});
  return b;
}
function strictValues(A,B){return {...proposed,...valid(B),n:A.n??TwinResearch.presets.standard.n};}
const capF=f=>one.sub(f??one);
function solveBoth(first={},second={},ceiling=Twin.run().cap){
  const left=solve(first,ceiling),right=solve(strictValues(first,second),ceiling);
  const a=left.values,b=right.values;
  // More stringent filtering cannot add triples. Taking every available
  // triple relaxes all remaining constraints. Minimize P=U-D next.
  const da=a.d,db=b.d.min(da);
  const own=zero.max(a.h.sub(da)),next=zero.max(b.h.sub(db));
  const pa=own.max(next);
  // Common twins and near products imply P_B >= T+N >= (1-f_A)*P_A.
  const carried=capF(a.f).mul(pa);
  const pb=next.max(carried);
  function terms(v,p,d){
    const s=v.s??one;
    const t={far:capF(v.f).mul(p).sub(v.n),
      parity:one.sub(s).mul(p).sub(one.add(s).mul(d)).div(2)};
    if(v.w!=null){
      t.score=p.mul(3).sub(d).sub(v.w).div(12);
      t.scoreOnly=zero.sub(d).sub(v.w).div(9);
    }
    return t;
  }
  const bounds={};
  for(const [id,v,p,d] of [['A',a,pa,da],['B',b,pb,db]]){
    for(const [k,x] of Object.entries(terms(v,p,d)))bounds[id+'.'+k]=x;
  }
  const T=Object.values(bounds).reduce((t,x)=>t.max(x),zero);
  const PA=pa.max(T),PB=pb.max(T);
  const N=capF(a.f).mul(PA).max(capF(b.f).mul(PB)).sub(T).max(0);
  function witness(v,P,D){
    const F=P.sub(T).sub(N),U=P.add(D);
    const S=P.sub(D).sub(T.mul(2)),W=P.mul(3).sub(D).sub(T.mul(12));
    if([U,D,N,F,T].some(x=>x.cmp(0)<0)||U.cmp(v.h)<0||D.cmp(v.d)>0||
       N.cmp(v.n)>0||F.cmp((v.f??one).mul(P))>0||S.cmp((v.s??one).mul(U))>0||
       v.w!=null&&W.cmp(v.w)>0||T.add(N).add(F).add(D).cmp(U)!==0)
      throw Error('No conclusion. The joint certificate failed a count check.');
    return {U,D,N,F,T,P,S,W};
  }
  const A=witness(a,PA,da),B=witness(b,PB,db);
  const best=left.minimum.max(right.minimum);
  if(B.F.cmp(A.F)>0||B.D.cmp(A.D)>0||T.cmp(best)<0)
    throw Error('No conclusion. The two tables must be nested.');
  const status=T.cmp(left.cap)>0?'contradiction':T.n?'positive':'allows-zero';
  const active=Object.keys(bounds).filter(i=>T.n&&!bounds[i].cmp(T));
  // Targets use a frozen lower bound on the relevant pool. Strengthening
  // a far-share input can only increase this floor on the narrower pool.
  function target(p,d,t){
    return {
      f:p.n?one.sub(a.n.add(t).div(p)):null,
      s:p.add(d).n?p.sub(d).sub(t.mul(2)).div(p.add(d)):null,
      w:p.mul(3).sub(d).sub(t.mul(12)).max(zero.sub(d).sub(t.mul(9)))
    };
  }
  const targets={A:target(pa,da,zero),B:target(pb,db,zero)};
  const improve={A:target(pa,da,T),B:target(pb,db,T)};
  const transfers={
    triples: b.d.sub(db),
    poolToA:pa.sub(own),
    commonToB:pb.sub(next)
  };
  // ChenBridge.comparison and .crossing. G is a separate count, not a
  // numerical input to the 22 bounds. Both targets are strict.
  const available=a.f!=null&&a.f.cmp(1)<0;
  const chen={closeOverGBelow:available?one.sub(a.f):null,
    gOverMAbove:available?a.n.div(one.sub(a.f)):null,
    // ChenCosts.floors is a conditional comparison with a separate
    // population. Do not inject it into the accepted two-filter optimum.
    trialMargin:a.f==null?null:one.sub(a.f).mul(q('0.400547')).sub(a.n)};
  return {status,minimum:T,chen,alone:{A:left.minimum,B:right.minimum},gain:T.sub(best),
    cap:left.cap,table:{A,B},floors:{A:pa,B:pb},caps:{A:da,B:db},
    transfers,targets,improve,active,bounds,values:{A:a,B:b}};
}
// Vary only the proposed B triple-price calculation and its associated
// survivor coefficient. Keep the user's signed and share limits fixed.
const model=TWIN_DATA.pricing['4/15'];
const fine={h:model.survivorFloor,d:model.directCeilings.at(-1)};
function comparePrices(a,b,cap,alternative=false){
  const series=alternative?model.withOptionalBoxPrice:model.directCeilings;
  return series.map((d,k)=>{
    const r=solveBoth(a,{...b,h:model.survivorFloor,d},cap);
    return {pieces:5*4**k,h:model.survivorFloor,d,trial:r.minimum,
      cutoff:r.targets.A.f,status:r.status,transfer:r.transfers.poolToA};
  });
}
const scope='A requires all prime factors of p+2 above (2X+2)^(1/4). B requires them above (2X+2)^(4/15). Both use the same X and forecast. T and N coincide for X ≥ 5. D and F can only decrease. Every analytical estimate is an explicit hypothesis.';
// The closed form in calculator/Chain.lean. Tighten the triple caps
// forward and the pool floors backwards. Twins and close products are
// shared by every filter, including the 3/11 filter.
function chain(v,n,cap,labels=v.map((_,i)=>String.fromCharCode(65+i))) {
  if(!v.length)throw Error('At least one filter is required.');
  let running=v[0].d;
  const d=v.map(x=>running=running.min(x.d));
  const h=[];
  running=zero;
  for(let i=v.length-1;i>=0;i--)h[i]=running=running.max(v[i].h.sub(d[i]));
  const common=v.reduce((b,x,i)=>b.max(capF(x.f).mul(h[i])),zero);
  const tests={};
  v.forEach((x,i)=>{
    const id=labels[i]+'.', p=h[i].max(common);
    if(x.f!=null)tests[id+'far']=capF(x.f).mul(h[i]).sub(n);
    if(x.s!=null)tests[id+'sign']=one.sub(x.s).mul(p).sub(one.add(x.s).mul(d[i])).div(2);
    if(x.w!=null){
      tests[id+'score']=p.mul(3).sub(d[i]).sub(x.w).div(12);
      tests[id+'scoreOnly']=zero.sub(d[i]).sub(x.w).div(9);
    }
  });
  const T=Object.values(tests).reduce((t,x)=>t.max(x),zero);
  const N=common.max(T).sub(T);
  const table=v.map((x,i)=>{
    const D=d[i], P=h[i].max(common).max(T), F=P.sub(T).sub(N), U=P.add(D),
      S=P.sub(D).sub(T.mul(2)), W=P.mul(3).sub(D).sub(T.mul(12));
    if([D,F,N,T].some(b=>b.cmp(0)<0)||N.cmp(n)>0||D.cmp(x.d)>0||U.cmp(x.h)<0||
      F.cmp((x.f??one).mul(P))>0||S.cmp((x.s??one).mul(U))>0||
      (x.w!=null&&W.cmp(x.w)>0)||U.cmp(T.add(N).add(F).add(D))!==0)
      throw Error('A joint count constraint failed.');
    return {T,N,F,P,D,U,S,W};
  });
  for(let i=1;i<table.length;i++){
    if(table[i].P.cmp(table[i-1].P)>0||table[i].D.cmp(table[i-1].D)>0)
      throw Error('Filter counts increased at a stricter cutoff.');
  }
  const status=T.cmp(cap)>0?'contradiction':T.n?'positive':'allows-zero';
  const active=Object.keys(tests).filter(k=>T.n&&tests[k].cmp(T)===0);
  return {minimum:T,status,active,table,tests,common,floors:h,caps:d};
}

const frontier=TWIN_DATA.tripleSweep;
const scope3='C requires every prime factor above (2X+2)^(3/11). The near and C triple caps are proved. Each level uses a different signed error. A trial lower bound on that error (in forecast units), the A and B floors, or the optional share and score bounds must be proved on the same intervals before a positive trial applies.';
const mid=TWIN_DATA.pricing['13/50'];
const middlePrices=[null,...mid.directCeilings,...mid.withOptionalBoxPrice];
function validThird(third={}){
  TwinScenario.only(third,['error','d','s','f','w','middle']);
  const {error='0',middle=0,...args}=third;
  if(!Number.isSafeInteger(middle)||middle<0||middle>=middlePrices.length)
    throw Error('Choose a listed 13/50 option.');
  if(typeof error!=='string'||!error.trim())throw Error('Specify the signed error as a decimal or fraction.');
  // Use the signed, unrestricted parser. w is not an additional score here.
  read({w:error});
  valid(args);
  return third;
}
function levels(joint,third={}) {
  const {error='0',middle=0,...args}=validThird(third);
  const err=read({w:error}).w;
  const c=read({d:frontier.provedCap,...args});
  const {A,B}=joint.values;
  const n=A.n.min(frontier.closeCap);
  const d=c.d.min(frontier.provedCap);
  const base=chain([A,B],n,joint.cap);
  if(!n.cmp(A.n)&&base.minimum.cmp(joint.minimum)!==0)
    throw Error('The two exact solvers disagree.');
  const filters=middle?[A,read({h:mid.survivorFloor,d:middlePrices[middle]}),B]:[A,B];
  const order=middle?['A','M','B','C']:['A','B','C'];
  const trials=frontier.ordinary.map(row=>{
    const x={...c,h:q(row.supply).add(err).max(0),n,d};
    const r=chain([...filters,x],n,joint.cap,order);
    const pool=x.h.sub(d).max(0);
    const f=pool.n?one.sub(n.div(pool)):null;
    const s=x.h.n?one.sub(d.mul(2).div(x.h)):null;
    const w=x.h.mul(3).sub(d.mul(4)).max(zero.sub(d));
    const need=A.f!=null&&A.f.cmp(1)<0?d.add(n.div(one.sub(A.f))).sub(row.supply):null;
    return {level:row.level,supply:x.h,pool,margin:pool.sub(n.mul(5)),
      fourFactors:row.fourFactors,strictTargets:{f,s,w,errorAboveForAFar:need},
      gain:r.minimum.sub(base.minimum),...r};
  });
  return {scope:scope3,order,middle,middleTrial:middle?{h:mid.survivorFloor,d:middlePrices[middle]}:null,errorFloor:err,errorProved:false,nearCap:n,tripleCap:d,
    usesTrialNear:n.cmp(frontier.closeCap)<0,usesTrialTriple:d.cmp(frontier.provedCap)<0,
    baseline:base.minimum,provedTwinFloor:zero,trials};
}
globalThis.TwinJoint={keys,proposed,fine,valid,solve:solveBoth,scope,comparePrices,chain,levels,validThird,middlePrices};
})();
