/* Rebuild the directed table audit. A graph path is a reason to inspect a
   transfer. It never authorizes plugging one row's value into another row. */
'use strict';
const fs=require('fs'),path=require('path'),assert=require('assert/strict');
require('../docs/data.js');require('../docs/engine.js');
const {F,q,run}=Twin, {rows,wheel,partners}=TWIN_DATA,b=run();
const eq=(x,y,tag)=>assert.equal(q(x).cmp(y),0,tag+' '+x+' versus '+y);
eq(b.sum.round(11,'up'),'2.07601163765','E2');
eq(b.rates.E3.round(11,'up'),'1.84155896095','E3');
eq(b.rates.E4,TWIN_DATA.brun.width,'E4');
eq(b.formerSizes,3401,'E8 old');eq(b.fordSizes,3509,'E8 50 marks');
// Evaluate each proved inequality independently of the exported syntax tree.
// Include endpoints just outside the UI grid and both discontinuities.
let stronger=0;
for(const L of [...Array.from({length:2000},(_,i)=>(i+1)*1000),0,1,751,752,753,999999,1000001]){
 const d=BigInt(L),n=(d+2n)/6n,g=F.sizes50(L);
 const cover=(2403n*n+115344n)/115345n-1n;
 const translated=500n*d>=376000n?(500n*d-376000n)/142529n:0n;
 const exact=d>=1000000n?3509n:0n;
 const target=[cover,translated,exact].reduce((a,b)=>a>b?a:b);
 assert.equal(g.d,1n);
 assert.equal(g.n,target,'export mismatch at '+L);
 if(L>=1000&&L%1000===0&&g.n>cover)stronger++;
}
for(let a=1;a<=100;a++){
 const r=run({scale:a});
 eq(r.provenSix,510*a,'E9 proved');eq(r.rates.E9,324*a,'E9 conditional');
}
console.log('E8 · 2,000 cutoffs and seven boundaries checked, stronger at',stronger,'· E9: all 100 scales');
eq(b.alternateCap,'3.185798639492895','E20 original product coefficient');
eq(b.groupBase,'3.185724292952299','grouped prime-product test');
eq(b.groupSigned,'3.185136280952299','stronger signed test');
eq(run({m:9}).signedHead,'-.005996006498026','grouped test at nine');
eq(b.alternateHead,'.346579443234075','I14 alternate');
eq(run({m:9,ceilingShift:10}).alternateHead,'-.006658365038622','I14 independent comparison');
eq(b.matchedKeep,TWIN_DATA.refinements.keptJoint,'E22 combined price');
eq(b.matchedNarrow,TWIN_DATA.refinements.narrowJoint,'E23 combined price');
eq(b.alternateCap,TWIN_DATA.refinements.upperJoint,'E20 alternative cap');
eq(b.matchedHead,'.346579443234075','I14 joint at 10');
eq(run({m:9}).matchedHead,'-.006658365038622','I14 joint at 9');
for(const credits of [0,50,100])for(const credit3 of [0,50,100]){
  const x=run({credits,credit3});
  eq(x.matchedKeep,x.keep,'shared E22');
  eq(x.matchedNarrow,x.narrow,'shared E23');
  assert(x.alternateCap.cmp(x.cap)>0);
  const pinned=run({credits,credit3,assume:{a:'3.1',l:'1.3',c:'.34'}});
  eq(x.matchedHead,pinned.matchedHead,'separate reference stays independent of pins');
}
eq(b.rates.E8,5596,'E8');eq(b.rates.E9,324,'E9');
eq(b.old.round(8,'down'),'26.01468994','E16');
eq(b.adjust.round(8,'down'),'26.05122716','E17');
eq(b.loss.round(11,'up'),'.99996808629','E18');
for(const id of ['E20','E21','E22','E23'])eq(b.rates[id],TWIN_DATA.refinements[id],id+' current theorem');
assert(b.amount.cmp( partners.full)>0&&b.cap.cmp(partners.ceiling)<0);
eq(F.headroom(9,b.cap,b.keep),'-.006073297329501282','limit at 9');
eq(F.headroom(9,b.cap.sub('.0065'),b.keep).cmp(0),1,'13 ticks');
eq(F.headroom(9,b.cap.sub('.006'),b.keep).cmp(0),-1,'12 ticks');
eq(Twin.finite.headroom(9,b.cap.sub('.0125'),b.keep).cmp(0),1,'finite 25 ticks');
eq(Twin.finite.headroom(9,b.cap.sub('.012'),b.keep).cmp(0),-1,'finite 24 ticks');
assert(b.keep.cmp(partners.supply['0.75'])>0 && b.narrow.cmp(partners.supply['0.6744'])>0);
eq(b.rates.I4,14286,'I4');eq(b.short,591463116,'I7');eq(b.count,591387840,'I8');
eq(b.reserve,1182850955,'I9');eq(b.safeMass,'24.559730','I10');
eq(b.multiple.round(3,'down'),'224.064','I12');
eq(b.multiplier,10,'I14');eq(b.head,'.347164510943195718','I14 allowance');
eq(q(6).div(q(2).pow(42)).div(F.check2()),31457280,'I17');
eq(b.selected.ratio.floor(),1150392,'I20');eq(b.budget,'24.55710854','I21');
assert(b.budget.cmp(F.smoothBudget().mul(1000000))>0);
eq(b.W[0].val,683017385,'original slots');eq(b.winner.p,53,'winning prefix');eq(b.selected.min,3016650,'prefix');eq(b.slots,380250,'joint positions');
eq(b.bill,'4.563','joint budget');eq(b.smooth.sub(b.bill),'19.99410854','trial slack');
assert.throws(()=>run({list:166}),/166/);
eq(run({list:295}).rates.E8,b.rates.E8,'preserve selection theorem');
eq(F.period34(),wheel.at(-1)[2],'period');eq(F.survivors34(),wheel.at(-1)[3],'survivors');
eq(F.K(),partners.K,'sieve constant');assert(b.rates.I10.cmp(F.newMass().mul(1000000))>0);
eq(F.upper(F.K(),F.pair()),partners.ceiling_rational,'exact upper');
eq(Twin.finite.pool(F.K(),partners.multiplicity_credit,partners.triple_credit),partners.full_rational,'exact lower');
eq(F.repeatRoom(b.T,b.P,b.V,1),F.room156(b.T,b.P,b.V),'first copy');
assert(run({m:9}).head.cmp(0)<0 && run({m:10}).head.cmp(0)>0);
assert(run({list:180}).rates.E8.cmp(5596)===0);
for(let k=2;k<=12;k++)assert(run({k:k-1}).residual.sub(run({k}).residual).cmp(591387840)>=0);
for(let i=16;i<=82;i++){
 const v=run({exp:i}),x=10n**BigInt(i);
 let least=x;
 for(const w of v.W){
   const y=(x+w.q.n-1n)/w.q.n*w.r.n;
   least=least<y?least:y;
   eq(w.val,y,'finite prefix '+i+' '+w.p);eq(w.min,least,'retained '+i+' '+w.p);
   const span=955041577211912190n*10471n;
   const joint=225n*1690n*((x+span-1n)/span);
   eq(w.retained,w.p<67||least<=joint?least:joint,'joint '+i+' '+w.p);
 }
}
// For each independently adjustable quantity, exercise its live downstream
// calculation with all unrelated inputs fixed. More than one input may
// underlie a single score, so test a specified perturbation only.
const probes={
 'E3>E2':{overlap:0},'E7>E8':{list:180},'E16>E18':{scoreChange:-10},
 'E17>I10':{weightChange:-10},'E20>I14':{ceilingShift:-300},'E21>E22':{credits:0},
 'E21>E23':{credit3:0},'E22>I14':{credits:0,credit3:0},'I2>I4':{bulk:7},
 'I19>I7':{k:2},'I19>I8':{k:2},'I20>I13':{stages:0},'I10>I12':{weightChange:10},
 'I10>I21':{weightChange:10}
};
const ids=Object.keys(rows),direct=new Map(),m=new Map(),evidence=[];
const put=(i,j,k)=>{assert(i!==j&&rows[i]&&rows[j]);const key=i+'>'+j;if(direct.has(key))assert.equal(direct.get(key),k);direct.set(key,k);};
for(const r of Object.values(rows))for(const [k,j] of r.links){
 if(k==='uses')put(j,r.id,'feeds');
 else {put(r.id,j,k);if(k==='shares')put(j,r.id,k);}
}
for(const [key,settings] of Object.entries(probes)){
 const [i,j]=key.split('>'),z=run(settings);assert.equal(direct.get(key),'feeds');
 assert(z.rates[i].cmp(b.rates[i])!==0,key);
 m.set(key,z.rates[j].cmp(b.rates[j])!==0?'changed in probe':'unchanged in probe');
 evidence.push({source:i,destination:j,settings,before:String(b.rates[j]),after:String(z.rates[j])});
}
function chain(i,j) {
 const queue=[[i]],seen=new Set([i]);
 for(const via of queue)for(const k of ids)if(!seen.has(k)&&direct.get(via.at(-1)+'>'+k)==='feeds'){
   if(k===j)return [...via,k];seen.add(k);queue.push([...via,k]);
 }
 return [];
}
const csv=['source,target,relation,feed_path,trial'];
const counts={};
for(const i of ids)for(const j of ids)if(i!==j){
 const key=i+'>'+j,route=chain(i,j),kind=direct.get(key)||(route.length?'indirect':'no mapped transfer');
 counts[kind]=(counts[kind]||0)+1;
 csv.push([i,j,kind,route.join(' > '),m.get(key)||''].join(','));
}
assert.equal(csv.length-1,ids.length*(ids.length-1));
for(const [n,s] of [['links.csv',csv.join('\n')+'\n'],['probes.json',JSON.stringify(evidence,null,2)+'\n']]){
 const dest=path.join(__dirname,n);
 if(process.argv.includes('--write'))fs.writeFileSync(dest,s);
 else assert.equal(fs.readFileSync(dest,'utf8'),s,n+' changed');
}
console.log(csv.length-1,'ordered pairs',counts,evidence.length,'input probes,',evidence.filter(v=>v.before!==v.after).length,'changed');
