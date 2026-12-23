/* Inverse problems for Calculator.direct and Calculator.LateWindow.at_infinity.
 * m is discrete. Once it is fixed every other constraint is linear.
 * Use exact fractions, retaining strict endpoints during elimination.
 */
(() => {
  'use strict';
  const {q,F}=Twin;
  const keys=['a','l','c','r'],zero=q(0),fee=F.debitHi(),feeLo=F.debitLo();
  const multipliers=Array.from({length:15},(_,i)=>i+2);
  const owns=(o,k)=>Object.hasOwn(o,k);
  const slot=(a=0,l=0,c=0,r=0)=>[a,l,c,r].map(q);
  const rule=(coeff,b=0,open=false)=>({coeff,b:q(b),open});
  // a upper bound on T/H, l lower bound on L/H, c retained floor,
  // r a proposed *upper* bound on the rejected count per forecast.
  const systems=new Map();
  function constraints(m,outer=false) {
    const id=outer?-m:m;
    if(systems.has(id))return systems.get(id);
    const rows=[
      rule(slot(-1)),rule(slot(0,-1)),rule(slot(0,0,-1),0,true),rule(slot(0,0,0,-1),0,true),  // rejection_positive
      rule(slot(0,-1,1),(outer?feeLo:fee).mul(-1),outer),     // certified_floor
      rule(slot(-m,m,0,-1),(outer?fee:feeLo).mul(m),true), // exact_compatibility
      m===1?rule(slot(0,0,-1,1),0,true):           // direct
        rule(slot(1,0,F.gain(m).mul(-1),1),F.headroom(m,0,0),true) // window
    ];
    systems.set(id,rows);
    return rows;
  }
  function bind(rows,i,v) {
    return rows.map(row=>{
      if(!row.coeff[i].n)return row;
      const coeff=row.coeff.slice(),b=row.b.sub(coeff[i].mul(v));
      coeff[i]=zero;
      return rule(coeff,b,row.open);
    });
  }
  // Fourier–Motzkin projection. Each negative/positive pair gives one
  // remaining inequality. If either endpoint was strict, so is the result.
  function eliminate(rows,i) {
    const up=[],down=[],out=[];
    for(const row of rows)(row.coeff[i].n<0n?down:row.coeff[i].n>0n?up:out).push(row);
    for(const lo of down)for(const hi of up) {
      const n=hi.coeff[i],d=lo.coeff[i];
      const b=lo.b.mul(n).sub(hi.b.mul(d));
      const coeff=lo.coeff.map((x,j)=>j===i?zero:x.mul(n).sub(hi.coeff[j].mul(d)));
      out.push(rule(coeff,b,lo.open||hi.open));
    }
    return out;
  }
  const within=(x,r)=>!!r&&(!r.lo||x.cmp(r.lo)>(r.left?0:-1))&&(!r.hi||x.cmp(r.hi)<(r.right?0:1));
  const singleton=x=>({lo:q(x),hi:q(x),left:false,right:false});
  function section(rows,k) {
    const index=keys.indexOf(k);
    for(let i=0;i<keys.length;i++)if(i!==index)rows=eliminate(rows,i);
    const s={lo:null,hi:null,left:false,right:false};
    for(const {coeff,b,open} of rows) {
      const a=coeff[index]||zero;
      if(!a.n){
        if(b.n<0n||(!b.n&&open))return null;
        continue;
      }
      const v=b.div(a);
      if(a.n<0n) {
        if(s.lo===null||v.cmp(s.lo)>0){s.lo=v;s.left=open;}
        else if(!v.cmp(s.lo))s.left||=open;
      } else {
        if(s.hi===null||v.cmp(s.hi)<0){s.hi=v;s.right=open;}
        else if(!v.cmp(s.hi))s.right||=open;
      }
    }
    if(s.lo&&s.hi&&(s.lo.cmp(s.hi)>0||(!s.lo.cmp(s.hi)&&(s.left||s.right))))return null;
    return s;
  }
  function combine(ranges) {
    const ordered=ranges.filter(Boolean).sort((x,y)=>x.lo.cmp(y.lo)||Number(x.left)-Number(y.left));
    const out=[];
    for(const v of ordered) {
      const z=out.at(-1);
      if(!z||(z.hi&&(z.hi.cmp(v.lo)<0||(!z.hi.cmp(v.lo)&&z.right&&v.left)))){out.push({...v});continue;}
      if(!z.hi)continue;
      if(!v.hi||v.hi.cmp(z.hi)>0){z.hi=v.hi;z.right=v.right;}
      else if(!v.hi.cmp(z.hi))z.right&&=v.right;
    }
    return out;
  }
  // Inputs are rationals. Leave the user's exact text in the field, even
  // when the display is rounded. Restrict public text length before parsing.
  // Reduction can turn a valid decimal numerator into an integer fraction
  // whose denominator exceeds the text limit. Keep its original spelling
  // only in those cases, so an accepted pin survives a copied link.
  const original=new WeakMap();
  const spelling=x=>original.get(x)??String(x);
  function read(k,raw) {
    if(raw instanceof Twin.Q&&k!=='m'&&keys.includes(k)&&raw.n>=0n)return raw;
    const t=String(raw).trim();
    if(![...keys,'m'].includes(k))throw new RangeError('Unknown input');
    if((t.includes('/')?t.split('/').some(v=>v.length>1024):t.length>160)||!/^(?:\d+(?:\.\d*)?|\.\d+)(?:\/[1-9]\d*)?$/.test(t))
      throw new RangeError('Use a nonnegative decimal or a fraction such as 1/3.');
    const z=q(t);
    if(k==='m') {
      if(z.d!==1n||z.cmp(2)<0||z.cmp(16)>0)throw new RangeError('Choose an integer from 2 to 16.');
      return Number(z.n);
    }
    const s=String(z);
    if(s.length>2048||(z.d===1n?s.length>160:s.split('/').some(x=>x.length>1024)))
      original.set(z,t);
    return z;
  }
  function project(pins,direct,outer=false) {
    const scales=direct?[1]:(owns(pins,'m')?[pins.m]:multipliers);
    const out=[];
    for(const m of scales) {
      let rows=constraints(m,outer);
      for(const [i,k] of keys.entries())if(owns(pins,k))rows=bind(rows,i,pins[k]);
      const next=keys.find(k=>!owns(pins,k));
      if(section(rows,next))out.push({m,rows});
    }
    return out;
  }
  // Identify minimal sets of locks whose release makes the constraints
  // feasible. This is exhaustive over the five lockable quantities.
  function releases(pins,direct) {
    const ks=Object.keys(pins),sets=[];
    for(let mask=1;mask<2**ks.length;mask++) {
      const free=ks.filter((k,i)=>mask&(1<<i));
      if(sets.some(s=>s.every(k=>free.includes(k))))continue;
      const less={...pins};for(const k of free)delete less[k];
      if(project(less,direct).length)sets.push(free);
    }
    return sets.sort((a,b)=>a.length-b.length);
  }
  // Choose a simple decimal strictly inside the interval when possible.
  // A singleton or a very narrow interval can require an exact fraction.
  function select(v,ref,high=false) {
    if(!v)throw Error('Empty target interval');
    if(!high&&within(ref,v))return ref;
    const above=high||!!v.hi&&ref.cmp(v.hi)>=0;
    const edge=above?v.hi:v.lo;
    for(let d=5;d<=16;d++) {
      const step=q(1).div(10n**BigInt(d));
      let z=edge.round(d,above?'down':'up');
      if(!within(z,v))z=z.add(above?step.mul(-1):step);
      if(within(z,v)&&(!high||z.n>0n))return z;
    }
    return v.hi?v.lo.add(v.hi).div(2):v.lo.add(1);
  }
  function check(m,v) {
    const a=q(v.a),l=q(v.l),c=q(v.c),r=q(v.r);
    const limit=m===1?c:F.headroom(m,a,c);
    const left=l.sub(fee);
    const lower=l.sub(feeLo).sub(a).mul(m).max(0);
    const failures=[];
    if(c.cmp(0)<=0)failures.push('empty');
    if(c.cmp(left)>0)failures.push('pool');
    if(r.cmp(lower)<=0)failures.push('consistency');
    if(limit.cmp(r)<=0)failures.push('budget');
    return {limit,lower,lowerStrict:true,left,slack:limit.sub(r),failures};
  }
  // The current settings are distinct from the solver's proposed witness.
  // A conjectural floor must never be used as a proved inequality.
  function assess(trial,direct=false,proposed=null) {
    const m=direct?1:trial.s.m;
    const test=check(m,{a:trial.cap,l:trial.amount,c:trial.keep,r:proposed??0});
    const fixed=proposed!=null;
    const issues=test.failures.filter(k=>fixed||!['consistency','budget'].includes(k));
    if(fixed&&q(proposed).n===0n)issues.unshift('zero');
    if(test.lower.cmp(test.limit)>=0)issues.push('noInterval');
    const predicted=q(m).mul(2).div(3);
    const below=test.limit.cmp(predicted)<=0||fixed&&q(proposed).cmp(predicted)<0;
    // A failure at an inner endpoint need not be a contradiction.
    const outerLeft=trial.amount.sub(feeLo);
    const outerLower=trial.amount.sub(fee).sub(trial.cap).mul(m).max(0);
    const hard=trial.keep.cmp(0)<=0||trial.keep.cmp(outerLeft)>=0||
      outerLower.cmp(test.limit)>=0||fixed&&(q(proposed).cmp(outerLower)<=0||q(proposed).cmp(test.limit)>=0);
    const precisionLimited=issues.length>0&&!hard;
    return {...test,m,issues,fits:precisionLimited?null:!issues.length,precisionLimited,fixed,predicted,below};
  }
  // Prefer the paper (or current trial) coefficients, then the closest
  // working scale. Only project for a new coefficient if this is necessary.
  function witness(feasible,pins,ref) {
    let candidates=feasible;
    const value={...pins};
    for(const k of ['a','l','c']){
      if(owns(pins,k))continue;
      const keep=[];
      for(const test of candidates) {
        const rows=bind(test.rows,keys.indexOf(k),ref[k]);
        if(section(rows))keep.push({m:test.m,rows});
      }
      if(keep.length){candidates=keep;value[k]=ref[k];}
    }
    const {m,rows:initial}=candidates.slice().sort((x,y)=>Math.abs(x.m-ref.m)-Math.abs(y.m-ref.m)||x.m-y.m)[0];
    let rows=initial;
    for(const k of ['c','l','a','r']) {
      if(owns(value,k))continue;
      const span=section(rows,k);
      value[k]=select(span,ref[k],k==='r');
      rows=bind(rows,keys.indexOf(k),value[k]);
    }
    value.m=m;
    // Re-evaluate independently through the arithmetic from Lean.
    const test=check(m,value);
    if(test.failures.length||keys.some(k=>value[k].cmp(0)<0)||
       Object.keys(pins).some(k=>q(value[k]).cmp(pins[k])))throw Error('Inconsistent target');
    return {value,test};
  }
  function solve(pins={},trial=Twin.run(),direct=false) {
    const fixed={};
    for(const k of Object.keys(pins)){
      if(direct&&k==='m')continue;
      fixed[k]=read(k,pins[k]);
    }
    const ref={m:direct?1:trial.s.m,a:trial.cap,l:trial.amount,c:trial.keep,r:zero};
    const options=project(fixed,direct);
    const scales=options.map(v=>v.m);
    if(!options.length)return {ok:false,fixed,ref,scales,precisionLimited:project(fixed,direct,true).length>0,releases:releases(fixed,direct)};
    const spans={};
    for(const k of keys)spans[k]=owns(fixed,k)?[singleton(fixed[k])]:
      combine(options.map(t=>section(t.rows,k)));
    const {value,test}=witness(options,fixed,ref);
    // Ranges with all *other* entries of the simultaneous witness held
    // constant. They are intentionally distinct from the joint projections.
    const local={};
    for(const k of keys) {
      let rows=constraints(value.m);
      for(const [i,h] of keys.entries())if(h!==k)rows=bind(rows,i,value[h]);
      local[k]=section(rows,k);
    }
    local.m=direct?[1]:multipliers.filter(m=>!check(m,value).failures.length);
    return {ok:true,fixed,ref,scales,spans,value,test,local};
  }
  globalThis.TwinTargets={read,spelling,solve,check,assess,within,fee,feeLo,keys,multipliers};
})();
