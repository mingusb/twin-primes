#!/usr/bin/env node
/* Re-run the worksheet's exact arithmetic on each real control. In
   addition, search all finite unsigned filter menus and test how
   independent share/score bounds can change the zero-twin boundary.
   Completeness for arbitrary real filter inputs is a separate theorem
   in Chain.lean. It is not inferred from any finite set of probes. */
'use strict';
const fs=require('node:fs'),path=require('node:path'),assert=require('node:assert/strict');
const G=require('./grid.cjs');
const {axes}=TwinScenario,{q}=Twin,one=q(1),zero=q(0),sweep=TWIN_DATA.tripleSweep;
const keys=Object.keys(axes);
const range=k=>{const [,l,h,j]=axes[k];return Array.from({length:(h-l)/j+1},(_,i)=>l+i*j);};
const uniq=a=>[...new Set(a)];
const count=a=>a.reduce((x,y)=>x*BigInt(y),1n);
const plain=o=>JSON.stringify(o,(_,x)=>typeof x==='bigint'||x instanceof Twin.Q?String(x):x);
const slots=['A','M','B','C'];

function observe(){
  const base=Twin.run();
  const fields=['slots','bill','maxPrice','P','T','V','viaP','viaT','residual','head','remaining',
    'trialLoss','cap','amount','keep','narrow','sum','safeMass','adjust','prime','multiplier','smooth'];
  function outputs(r){
    return {...Object.fromEntries(fields.map(k=>[k,String(r[k])])),
      ...Object.fromEntries(Object.entries(r.rates).map(([k,v])=>[k,String(v)])),
      correction:String(TwinScenario.correction(r.s.v))};
  }
  const expected={
    exp:'I11',stages:'I20',price:'bill',k:'I19',pcap:'viaP',tcap:'viaT',twins:'V',
    scoreChange:'E16',weightChange:'E17',credits:'E21',credit3:'E21',ceilingShift:'E20',
    m:'head',loss:'trialLoss',width:'E4',overlap:'E3',tail:'E2',cut:'E8',list:'E7',
    bulk:'I2',scale:'E9',j:'I15',errors:'I18',debit:'I18',v:'correction'
  };
  assert.deepEqual(Object.keys(expected),keys);
  const controlMap={}, ref=outputs(base);
  let ticks=0;
  for(const k of keys){
    const seen=new Set(),changed=new Set(),route=new Set();
    for(const v of range(k)){
      const s={[k]:v};
      const decoded=G.decodeSliders(G.rankSliders(s));
      assert.equal(decoded[k],v);
      const raw=Twin.run(s),actual=outputs(raw);
      for(const j of Object.keys(actual))if(actual[j]!==ref[j])changed.add(j);
      if(['amount','keep','head','trialLoss','cap'].some(j=>actual[j]!==ref[j]))route.add('rejection');
      if(actual.cap!==ref.cap)route.add('filter consistency');
      seen.add(actual[expected[k]]);
      ticks++;
    }
    assert(changed.has(expected[k]),k+' does not affect '+expected[k]);
    controlMap[k]={ticks:range(k).length,distinct:seen.size,changes:[...changed],routes:[...route]};
  }
  const allRows=Object.keys(TWIN_DATA.rows);
  const changedRows=uniq(Object.values(controlMap).flatMap(x=>x.changes)).filter(k=>allRows.includes(k));
  const fixed=allRows.filter(k=>!changedRows.includes(k));
  assert.equal(allRows.length,49);
  assert(allRows.every(k=>TwinScenario.context(k).family));
  const directOrWindow=Object.keys(controlMap).filter(k=>controlMap[k].routes.length);
  assert.deepEqual(directOrWindow.sort(),['ceilingShift','credit3','credits','loss','m']);
  return {allRows:allRows.length,sliderGrid:G.total(G.controls),ticks,controlMap,directOrWindow,
    computedRows:changedRows.length,otherRows:fixed,
    scope:'Each slider tick against the default worksheet, plus the interaction checks in enumeration.json. Fixed rows may supply constants or definitions. The E26 correction is separate from its reference row.'};
}

function textAndPins(){
  const sample={a:'3.1',l:'1.07',c:'.39',windowR:'0.40',directR:'0.21',
    Ah:'1',Ad:'.4',An:'.08',Af:'4/5',As:'.07',Aw:'.6',
    Bh:'.8',Bd:'.31',Bf:'81/100',Bs:'.17',Bw:'1.01',
    Cerror:'-1/111',Cd:'.299',Cf:'.84',Cs:'1/6',Cw:'1.12',Cmiddle:'5'};
  assert.deepEqual(Object.keys(sample),G.fields);
  const checks=[];
  for(const key of G.fields)for(const method of ['direct','window']){
    const o={method,[key]:sample[key]};
    const decoded=G.at(G.address(o));
    assert.equal(decoded[key],sample[key]);
    const t=G.evaluate(decoded);
    const v=q(sample[key]);
    if(['a','l','c'].includes(key))assert.equal(t.worksheet.pins[key].cmp(v),0);
    else if(key.endsWith('R')){
      if(key===method+'R')assert.equal(t.worksheet.pins.r.cmp(v),0);
      else assert.equal(t.worksheet.pins.r,undefined);
    }else if(key[0]==='C'){
      const c=t.levels;
      if(key==='Cmiddle')assert.equal(c.middle,5);
      else if(key==='Cerror')assert.equal(c.errorFloor.cmp(v),0);
      else if(key==='Cd')assert.equal(c.tripleCap.cmp(v),0);
      else assert(c.trials.every(x=>Object.keys(x.tests).some(k=>k.startsWith('C.'))));
    }else assert.equal(t.filters.values[key[0]][key[1]].cmp(v),0);
    checks.push([method,key]);
  }
  const full={...sample,pinnedM:9};
  for(const method of ['window','direct']){
    const t=G.evaluate(G.at(G.address({...full,method})));
    assert.equal(t.worksheet.pins.m,method==='direct'?undefined:9);
    assert.deepEqual(t.levels.order,slots);
  }
  const stored={windowR:'1/7',directR:'5/17',research:{w:'-1/3'},second:{s:'-1'},third:{error:'-1/100',middle:5,f:'.82'}};
  for(const direct of [false,true]){
    const p={m:9,r:q(direct?'5/17':'1/7')};
    const hash=TwinScenario.encode(direct,p,{...Twin.inputs},stored);
    const z=TwinScenario.decode(hash);
    assert.deepEqual(z.third,stored.third);
    assert.deepEqual(z.second,stored.second);
    assert.deepEqual(z.research,stored.research);
    assert.equal(String(z.pins.r),String(p.r));
  }
  const t=Twin.run(),raw={a:t.cap,l:t.amount,c:t.keep,r:q('.4')};
  let total=0;
  for(const m of [1,...range('m'),null])for(let mask=0;mask<16;mask++){
    const pins=m!=null&&m>1?{m}:{};
    TwinTargets.keys.forEach((k,i)=>{if(mask&(1<<i))pins[k]=raw[k];});
    const s=TwinTargets.solve(pins,t,m===1);
    if(s.ok)assert.equal(s.test.failures.length,0);
    total++;
  }
  return {textFields:G.fields,roundTrips:checks.length,rejectionMasks:total,
    scope:'All sixteen combinations of four fixed or free pins at direct, fifteen fixed multipliers and free multiplier. Uses the displayed coefficients and R=0.4.'};
}

const bills=p=>[...p.directCeilings,...p.withOptionalBoxPrice];
function menus(){
  const a=TWIN_DATA.pricing['1/4'],b=TWIN_DATA.pricing['4/15'];
  const m=TWIN_DATA.pricing['13/50'];
  assert.deepEqual(Object.keys(TWIN_DATA.pricing).sort(),['1/4','13/50','4/15'].sort());
  const allD=[sweep.provedCap,sweep.target,...sweep.rows.flatMap(t=>Object.values(t.caps))];
  const allH=['0',sweep.trialSupply,...sweep.ordinary.map(e=>e.supply)];
  const product=(hs,ds)=>hs.flatMap(h=>ds.map(d=>({h:q(h),d:q(d)})));
  const A=product(['0.879',a.unmarkedFloor,a.survivorFloor],['.590',...bills(a)]);
  const M=[null,...product([m.survivorFloor],bills(m))];
  const B=product(['0.7079',b.survivorFloor],['.309',...bills(b)]);
  const C=product(allH,allD).map(x=>({...x,d:x.d.min(sweep.provedCap)}));
  const N=['.08001',...a.closeCeilings,sweep.closeCap].map(x=>q(x).min(sweep.closeCap));
  const unique=list=>Array.from(new Map(list.map(v=>[plain(v),v])).values());
  const menus=[A,M,B,C,N], sizes=menus.map(t=>t.length);
  const [aa,mm,bb,cc,nn]=menus.map(unique);
  // Sorted by cutoff, the menus here have strictly separated triple
  // budgets. Verify instead of assuming this when the data change.
  const max=(xs)=>xs.reduce((a,b)=>a.max(b)), min=xs=>xs.reduce((a,b)=>a.min(b));
  for(const [L,R] of [[aa,mm],[mm,bb]]){
    assert(min(L.filter(Boolean).map(x=>x.d)).cmp(max(R.filter(Boolean).map(x=>x.d)))>0);
  }
  // Pool floors depend on the surviving cap prefix and the suffix
  // maximum. Group identical suffixes with multiplicity, losslessly.
  const key=x=>String(x);
  const expand=(table,items,carry)=>{
    const groups=new Map();
    for(const s of table.values())for(const x of items){
      const r=carry(s,x), k=r.signature;
      if(!groups.has(k))groups.set(k,{...r,count:0n});
      groups.get(k).count+=s.count;
    }
    return groups;
  };
  // Keep B's cap until the smaller C cap has been taken. Never round.
  const BC=new Map();
  for(const b of bb)for(const c of cc){
    const floor=c.h.sub(c.d.min(b.d)).max(0);
    const p=floor.max(b.h.sub(b.d));
    const signature=key(p);
    if(!BC.has(signature))BC.set(signature,{p,count:0n});
    BC.get(signature).count++;
  }
  const MB=expand(BC,mm,(s,x)=>{
    const p=x?s.p.max(x.h.sub(x.d)):s.p;return {signature:key(p),p};
  });
  const AB=expand(MB,aa,(s,x)=>{
    const p=s.p.max(x.h.sub(x.d));return {signature:key(p),p};
  });
  let points=0n,room=0n,best=null,worst=null;
  for(const {p,count} of AB.values())for(const n of nn){
    const f=one.sub(n.div(p));points+=count;
    if(f.cmp('0.8')>0)room+=count;
    if(!best||f.cmp(best)>0)best=f;
    if(!worst||f.cmp(worst)<0)worst=f;
  }
  assert.equal(points,count([aa.length,mm.length,bb.length,cc.length,nn.length]));
  assert(AB.size>1);
  // Universal all-zero-twin witness: one common pool can be chosen at
  // the largest h. All its members can be far products, D=N=T=0.
  const ceiling=max([...aa,...mm,...bb,...cc].filter(Boolean).map(u=>u.h));
  assert([...aa,...mm,...bb,...cc].filter(Boolean).every(u=>u.h.cmp(ceiling)<=0&&u.d.cmp(0)>=0));
  assert(nn.every(n=>n.cmp(0)>=0));
  const ordinary=sweep.ordinary.map(t=>q(t.supply));
  assert.equal(ordinary.length,7);
  return {slots:['A','M or off','B','C','N'],sizes,combinations:count(sizes),
    uniqueSizes:[aa,mm,bb,cc,nn].map(t=>t.length),points,pools:AB.size,
    positiveWithoutSeparation:0,zeroWitness:{T:0,N:0,D:0,F:ceiling},
    withAssumed80Percent:room,lowestStrictFarThreshold:worst,highestStrictFarThreshold:best,
    scope:'Finite unsigned menus after intersecting the proved N and C triple caps. Includes explicitly hypothetical combinations. The all-far allocation covers the entire menu without any sign, score or far input. The 80% column tests one hypothetical A share.'};
}

const report={axes:observe(),pins:textAndPins(),menu:menus()};
const receipt=path.join(__dirname,'coverage.json');
const out=JSON.stringify(JSON.parse(plain(report)),null,2)+'\n';
if(process.argv[2]==='--write')fs.writeFileSync(receipt,out);
else if(process.argv[2]==='--check')assert.equal(out,fs.readFileSync(receipt,'utf8'));
else process.stdout.write(out);
if(process.argv[2])console.log('PASS',report.axes.ticks,'slider ticks,',report.pins.roundTrips,'mode and field checks,',report.menu.points,'distinct unsigned tuples,',report.menu.positiveWithoutSeparation,'forcing twins on their own.');
