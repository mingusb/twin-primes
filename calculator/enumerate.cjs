#!/usr/bin/env node
/* Exact counts over the live slider axes. No random samples.
   We count the local comparisons by sorted thresholds. Global products
   are never assumed independent when they share an input. */
'use strict';
const G=require('./grid.cjs'),assert=require('node:assert/strict'),fs=require('node:fs'),path=require('node:path');
const {q,F}=Twin,{axes}=TwinScenario;
const vals=k=>{const [,lo,hi,step]=axes[k];return Array.from({length:(hi-lo)/step+1},(_,i)=>lo+i*step)};
const at=(k,i)=>vals(k).at(i);
const total=keys=>keys.reduce((n,k)=>n*BigInt(vals(k).length),1n);
const by=(a,b)=>a.cmp(b);
function countBelow(arr,x,eq=false){
  let i=0,j=arr.length;
  while(i<j){
    const mid=(i+j)>>>1;
    if(arr[mid].cmp(x)<(eq?1:0))i=mid+1;else j=mid;
  }
  return i;
}
function marginLookup(scores){
  const a=scores.sort(by);
  return x=>countBelow(a,x);
}
function inventory(){
  const model=fs.readFileSync(path.join(__dirname,'Grid.lean'),'utf8');
  const ns=JSON.parse(model.match(/def sliders : List ℕ :=\s*(\[[\d,]+\])/)[1]);
  assert.deepEqual(ns,G.controls.map(Number));
  assert.equal(G.total(G.controls),BigInt(model.match(/size sliders = (\d+)/)[1]));
  const ui=fs.readFileSync(path.join(__dirname,'../docs/worksheet.js'),'utf8');
  const parts=[...ui.matchAll(/^  \['([a-z]+)','[^']+','[^']+',\[(.*?)\],\[(.*?)\]\]/gm)];
  const blocks=parts.map(([,id,names,targets])=>{
    const keys=names.replaceAll("'","").split(',').filter(Boolean);
    const rows=targets.replaceAll("'","").split(',').filter(Boolean);
    return {id,keys,rows,points:total(keys)};
  });
  assert.deepEqual(blocks.flatMap(p=>p.keys).sort(),Object.keys(axes).sort());
  assert.deepEqual(blocks.flatMap(p=>p.rows).sort(),Object.keys(TWIN_DATA.rows).sort());
  const actual=blocks.reduce((v,b)=>v*b.points,1n);
  assert.equal(G.total(G.controls),actual);
  return {rows:blocks.flatMap(b=>b.rows).length,axes:ns.length,sliderGrid:actual,blocks};
}
function partners(){
  const supplies=[],kept=[],narrow=[],tops=[],losses=[],costs=[];
  const u=F.liveC(),v=F.denseJ();
  for(const i of vals('credits'))for(const j of vals('credit3')){
    const l=F.fullPool(F.K(),F.earnedSix(q(u).mul(i).div(100)),q(v).mul(j).div(100)).round(15,'down');
    const c=l.sub(F.debitHi()).max(0).round(15,'down');
    assert(c.n>0n&&c.add(TwinTargets.fee).cmp(l)<=0);
    supplies.push(l);kept.push(c);
    narrow.push(F.keep(l,F.K(),F.liveStrip()).max(0).round(14,'down'));
  }
  const baseline=Twin.run();
  for(const change of vals('ceilingShift'))tops.push(baseline.cap.add(q(change).div(10000)));
  // 0 is an infeasible rejection bound. An unpinned field is a separate
  // inverse question. Here each slider tick is interpreted as a trial.
  for(const tick of vals('loss'))if(tick>0)losses.push(q(tick).div(1000));
  for(const top of tops)for(const loss of losses)costs.push(top.add(loss));
  kept.sort(by);supplies.sort(by);narrow.sort(by);tops.sort(by);
  assert(supplies.at(-1).cmp(tops[0])<0); // consistency lower limit is exactly 0
  const count=marginLookup(costs);
  const scales=[];
  for(const m of [1,...vals('m')]){
    let window=0,aggregate=0;
    for(const c of kept){
      if(m>1)window+=count(F.headroom(m,0,c));
      aggregate+=countBelow(losses,c.mul(m))*tops.length;
    }
    assert(window<=aggregate);
    scales.push({m,window:m>1?window:null,aggregate,
      baseLimit:baseline.keep.mul(m),baseWindow:m>1?F.headroom(m,baseline.cap,baseline.keep):null});
  }
  return {perScale:tops.length*kept.length*vals('loss').length,thresholds:kept.length*vals('m').length,
    ranges:{E20:[tops[0],tops.at(-1)],E21:[supplies[0],supplies.at(-1)],
      E22:[kept[0],kept.at(-1)],E23:[narrow[0],narrow.at(-1)]},
    normalizedLimit:baseline.keep,scales,
    windowFits:scales.slice(1).reduce((n,e)=>n+e.window,0),
    aggregateFits:scales.slice(1).reduce((n,e)=>n+e.aggregate,0)};
}
function weights(){
  const budgets=[], adjusted=[],masses=[],slots=[];
  for(const i of vals('scoreChange'))for(const j of vals('weightChange')){
    const p=F.floorP().add(q(i).div(10000000)), d=F.capNew().add(q(j).div(10000000));
    const a=F.margin(p,d,F.price()).round(6,'down');
    assert(a.n>0n);masses.push(a);adjusted.push(F.score(p,d));
    budgets.push(Twin.safeBudget(p,d));
  }
  budgets.sort(by);masses.sort(by);adjusted.sort(by);
  let within=0,all=0;const widths=[];
  for(const exp of vals('exp')){
    let yes=0,count=0;
    const x=q(10).pow(exp),W=Twin.wheelValues(exp);
    for(const j of vals('stages')){
      const b=F.ceiling(x,x,0,1,x,156,W[j].retained);
      // Check every k explicitly. The repeated-label room is nonbinding.
      for(const k of vals('k'))assert.equal(b.cmp(F.ceiling(x,x,0,k,x,156,W[j].retained)),0);
      slots.push(b);
      for(const p of vals('price')){
        yes+=budgets.length-countBelow(budgets,b.mul(p).div(1000000));
        count+=budgets.length;
      }
    }
    within+=yes;all+=count;
    widths.push({exp,within:yes,total:count,bestSlots:W.at(-1).retained});
  }
  const best=widths.filter(w=>w.within>0).at(-1);
  return {axesWithoutRedundantK:all,within,axesWithK:all*vals('k').length,
    lastAffordableExponent:best.exp,lastAffordableCount:best.within,
    budgetRange:[budgets[0],budgets.at(-1)],massRange:[masses[0],masses.at(-1)],
    adjustedRange:[adjusted[0],adjusted.at(-1)],uniqueSlots:new Set(slots.map(String)).size};
}
function other(){
  let possible=0,count=0;
  for(const k of vals('k'))for(const p of vals('pcap'))for(const t of vals('tcap')){
    const room=F.repeatRoom(t*1e9,p*1e9,0,k);
    for(const v of vals('twins')){
      if(room.cmp(v*1e6)>=0)possible++;
      count++;
    }
  }
  const sums=[],tails=[];
  for(const width of vals('width')){
    const h=F.left19().add(F.width(F.left19(),F.right19()).mul(width).div(100));
    for(const overlap of vals('overlap'))sums.push(h.sub(F.directDiscount().mul(overlap).div(100)));
  }
  sums.sort(by);
  for(const tail of vals('tail'))tails.push(q('.2344526767').add(q(tail).div(1000000)));
  const reference=Twin.run().sum;
  const below=tails.reduce((c,t)=>c+countBelow(sums,reference.sub(t)),0);
  let hypothetical=0,certified=0;
  for(const cut of vals('cut')){
    const cert=F.sizes34(cut).max(F.density(cut,181));
    for(const list of vals('list')){
      const gain=F.density(cut,list).cmp(cert)>0;
      if(gain){assert(list<181);hypothetical++;}else certified++;
    }
    for(const k of vals('bulk'))assert(F.spectrum(cut,k).n>0n);
  }
  const scale=vals('scale').map(a=>F.six(a,54)),costs=new Set();
  for(const e of vals('errors'))for(const d of vals('debit'))costs.add(e*d);
  const js=vals('j').map(j=>F.falsePartners(j));
  const corrections=vals('v').map(TwinScenario.correction);
  for(const arr of [scale,js])assert(arr.every((w,i)=>!i||w.cmp(arr[i-1])>0));
  assert(corrections.every((w,i)=>!i||w>corrections[i-1]));
  return {repeatedLabels:{possible,total:count},brun:{below,points:sums.length*tails.length,
    low:sums[0].add(tails[0]),high:sums.at(-1).add(tails.at(-1))},
    sizes:{hypotheticalImprovements:hypothetical,unchanged:certified,scales:scale.length},
    screening:{prices:costs.size,blocks:js.length,corrections:corrections.length}};
}

function menus(){
  const a=TWIN_DATA.pricing['1/4'],b=TWIN_DATA.pricing['4/15'];
  const d=(x,d0)=>[d0,...x.directCeilings,...x.withOptionalBoxPrice];
  const options={Ah:['0.879',a.unmarkedFloor,a.survivorFloor],Ad:d(a,'0.590'),
    Bh:['0.7079',b.survivorFloor],Bd:d(b,'0.309'),n:['0.08001',...a.closeCeilings]};
  const widths=Object.values(options).map(xs=>BigInt(xs.length)),limit=Twin.run().cap;
  let widest=null,weakest=null,signed=null,score=null,positive=0;
  const far=new Set(),strict=new Set();
  for(const [index,digits] of G.range(widths)){
    const [h,d,H,D,n]=Object.values(options).map((xs,j)=>xs[Number(digits[j])]);
    const z=TwinJoint.solve({h,d,n},{h:H,d:D},limit);
    const w=TwinSurface.inspect(z);
    if(w.maximum.n)positive++;
    const {A,B}=z.targets;
    far.add(String(A.f));strict.add(String(B.f));
    const item={index,h,d,H,D,n,f:A.f,s:A.s,w:A.w};
    if(!widest||widest.f.cmp(A.f)<0)widest=item;
    if(!weakest||weakest.f.cmp(A.f)>0)weakest=item;
    if(!signed||signed.s.cmp(A.s)<0)signed=item;
    if(!score||score.w.cmp(A.w)<0)score=item;
  }
  assert.equal(positive,0);
  return {estimates:'Conditional coefficient menu. No observed or inferred prime counts.',
    options,combinations:G.total(widths),positiveWithoutTest:positive,
    differentFarTargets:{A:far.size,B:strict.size},widest,weakest,signed,score};
}
function subsetAudit(){
  const t=Twin.run(), A={f:'.79'},B={},z=TwinJoint.solve(A,B,t.cap);
  const {values,...filters}=TwinSurface.sweep(z);
  // Four locks, at m=1 (direct) and m=2..16 (window). Free inputs may
  // assume any value in the exact target model. Use the example R=0.40.
  const ref=[t.cap,t.amount,t.keep,q('.40')],names=['a','l','c','r'];
  let tests=0,fits=0,conflict=0,undecided=0;
  const byM=[];
  for(const m of [1,...vals('m')]){
    let n=0;
    for(const [i] of G.range([16n])){
      const pins=m===1?{}:{m};
      names.forEach((k,j)=>{if(Number(i)&1<<j)pins[k]=ref[j]});
      const s=TwinTargets.solve(pins,t,m===1);
      tests++;
      if(s.ok){fits++;n++;}else if(s.precisionLimited)undecided++;else conflict++;
    }
    byM.push({m,fits:n});
  }
  assert.equal(tests+values.length,2304);
  return {count:tests+values.length,example:{A,B,R:'0.40'},filters,
    rejectionLocks:{tests,fits,conflict,undecided,byM}};
}
function settingsCheck(){
  const raw=['','','0','.5','1/3','-1','0'.repeat(199)+'9','1'.repeat(1023)+'/'+'1'.repeat(1024)];
  for(const x of raw)assert.equal(G.decodeWord(G.encodeWord(x)),x);
  const size=G.total(G.controls);
  for (const id of [0n,size/2n,size-1n,G.rankSliders({})])
    assert.equal(G.rankSliders(G.decodeSliders(id)),id);
  assert.throws(()=>G.decodeSliders(size));
  const o={inputs:{m:12},method:'direct',pinnedM:16,windowR:'0',directR:'.034',a:'2',Af:'0.79',Bw:'-14/3'};
  const address=G.address(o);
  assert.equal(G.address(G.at(address)),address);
  assert.equal(G.evaluate(G.at(address)).worksheet.direct,true);
  const a=[...G.entries(0n,14n)];
  assert.equal(a.length,11);
  for(const [i,x] of a)assert.equal(G.address(x),i);
}
// Use Lean's 22 irredundancy witnesses as cross-language regression tests.
// Each must trigger just its own numbered inequality, with T = 1 feasible.
function checkWitnesses(){
  for(const {id,A,B} of require('./lean_cases.cjs')){
    const result=TwinSurface.inspect(TwinJoint.solve(A,B));
    assert.deepEqual(result.positive,[id]);
    assert(result.maximum.cmp(1)<=0);
  }
}
checkWitnesses();
settingsCheck();
const result={grid:inventory(),subsets:subsetAudit(),menus:menus(),rejections:partners(),weights:weights(),other:other()};
const output=JSON.stringify(result,(k,v)=>typeof v==='bigint'||v instanceof Twin.Q?String(v):v,2)+'\n';
const receipt=path.join(__dirname,'enumeration.json');
if(process.argv[2]==='--write')fs.writeFileSync(receipt,output);
else if(process.argv[2]==='--check'){
  assert.equal(output,fs.readFileSync(receipt,'utf8'));
  console.log('Matched all 22 Lean witnesses, 25 slider domains, 49 rows, 2,304 masks and '+result.menus.combinations+' price combinations.');
}else process.stdout.write(output);
