/* Serializable calculator inputs and shareable links. */
(() => {
'use strict';
const {q,inputs}=Twin;
const sup=n=>String(n).split('').map(v=>'⁰¹²³⁴⁵⁶⁷⁸⁹'[v]||'⁻').join('');
const commas=s=>s.replace(/\B(?=(\d{3})+(?!\d))/g,',');
const plus=x=>x>0?'+'+x:x<0?'−'+Math.abs(x):'0';
const axes={
 exp:['Interval width',16,82,1,n=>'10'+sup(n)],
 stages:['Primes available',0,24,1,n=>n?'through '+TWIN_DATA.wheel[n-1][0]:'none'],
 price:['Smooth weight per start',1,40,1,n=>n+' × 10⁻¹²'],
 k:['Copies per label',1,12,1,n=>n+'×'],
 pcap:['All prime starts',1,20,1,n=>n+' billion'],
 tcap:['With a gap ≤ 10⁶',1,20,1,n=>n+' billion'],
 twins:['Twin starts guaranteed',0,300,10,n=>n+' million'],
 scoreChange:['Numerator shift',-60,60,1,n=>plus(n/10)+' ppm'],
 weightChange:['Adjusted cost shift',-60,60,1,n=>plus(n/10)+' ppm'],
 credits:['Six-factor correction',0,100,1,n=>n+'%'],
 credit3:['Three-factor correction',0,100,1,n=>n+'%'],
 ceilingShift:['Twin ceiling change',-300,300,5,n=>plus(n/1e4)],
 m:['Scale multiplier',2,16,1,n=>n+'×'],
 loss:['Trial rejections · H(y)',0,1400,10,n=>(n/1000).toFixed(2)],
 width:['Partial-sum width',1,200,1,n=>n+'%'],
 overlap:['Overlap removed',0,100,1,n=>n+'%'],
 tail:['Tail allowance shift',-50,50,1,n=>plus(n)+' ppm'],
 cut:['Largest gap considered',1000,2000000,1000,n=>commas(String(n))],
 list:['List length',167,300,1,n=>n+' marks'],
 bulk:['Sizes through 208',6,14,1,n=>n+' sizes'],
 scale:['Positive multiplier a',1,100,1,String],
 j:['Block index j',15,100,1,String],
 errors:['Screening errors E',1,1000,1,String],
 debit:['Cost per error D',1,1000,1,String],
 v:['Triple logarithm v',4096,65536,128,n=>commas(String(n))]
};

const url=globalThis.location?.href?.split('#')[0] ||
  (typeof __dirname==='string' ? require('node:url').pathToFileURL(require('node:path').join(__dirname,'index.html')).href : 'index.html');
const keys=['m','a','l','c','r'];
function only(o,allowed){
  if(!o||Array.isArray(o)||typeof o!=='object')throw Error('An object is required.');
  for(const k of Object.keys(o))if(!allowed.includes(k))throw Error('Unknown field '+k);
}
function parse(o={}) {
  only(o,['method','pins','inputs']);
  const direct=o.method==='direct';
  if(o.method!=null&&!direct&&o.method!=='window')throw Error('Use window or direct.');
  const p=o.pins??{},s=o.inputs??{},pins={},settings={};
  only(p,keys);only(s,Object.keys(axes));
  for(const [k,n] of Object.entries(s)){
    const [title,lo,hi,step]=axes[k];
    if(k==='width'&&n===0)throw Error('An exact finite twin sum through 10¹⁹ cannot equal the fixed decimal endpoint. The term 1/3 occurs only once.');
    if(k==='list'&&n<167)throw Error('A certified 166-integer counterexample rules out list lengths below 167. Try 181 for the proved theorem.');
    if(!Number.isSafeInteger(n)||n<lo||n>hi||(n-lo)%step)
      throw Error(title+' must be an integer from '+lo+' to '+hi+' in steps of '+step+'.');
    settings[k]=n;
  }
  for(const [k,x] of Object.entries(p)) {
    if(typeof x!=='string'&&!Number.isSafeInteger(x))throw Error('Use strings for exact decimals, e.g. "0.40".');
    if(direct&&k==='m')throw Error('A direct test has no multiplier. Use the window test to pin m.');
    pins[k]=TwinTargets.read(k,x);
  }
  if(!direct&&settings.loss!=null&&pins.r==null)pins.r=q(settings.loss).div(1000);
  delete settings.loss;
  return {direct,pins,settings};
}
function encode(direct,pins,settings,stash={}){
  const body={method:direct?'direct':'window',pins:{},inputs:{}};
  for(const k of keys)if(pins[k]!=null&&(!direct||k!=='m'))body.pins[k]=TwinTargets.spelling(pins[k]);
  for(const k of Object.keys(axes))if(k!=='loss'&&settings[k]!=null&&settings[k]!==inputs[k])body.inputs[k]=settings[k];
  if(direct&&(pins.m!=null||stash.windowR!=null))body.window={m:pins.m,r:stash.windowR==null?undefined:TwinTargets.spelling(stash.windowR)};
  if(!direct&&stash.directR!=null)body.directR=TwinTargets.spelling(stash.directR);
  if(stash.research&&Object.keys(stash.research).length)body.research=stash.research;
  if(stash.second)body.second=stash.second;
  if(stash.third)body.third=TwinJoint.validThird(stash.third);
  return '#trial='+encodeURIComponent(JSON.stringify(body));
}
function decode(hash) {
  if(!hash.startsWith('#trial=')||hash.length>24000)throw Error('Invalid scenario link.');
  const raw=JSON.parse(decodeURIComponent(hash.slice(7)));
  only(raw,['method','pins','inputs','window','directR','research','second','third']);
  const {window:other,directR,research,second,third,...base}=raw;
  const t=parse(base);
  if(research!=null){globalThis.TwinResearch.read(research);t.research=research;}
  if(second!=null)t.second=globalThis.TwinJoint.valid(second);
  if(third!=null)t.third=globalThis.TwinJoint.validThird(third);
  if(other!=null){
    if(!t.direct)throw Error('Only direct links can store a separate window.');
    only(other,['m','r']);
    t.window=parse({pins:other}).pins;
  }
  if(!t.direct&&directR!=null)t.directPin=TwinTargets.read('r',directR);
  return t;
}
function evaluate(o) {
  const {direct,pins,settings}=parse(o);
  const r=Twin.run({...settings,m:pins.m??settings.m??inputs.m,assume:{...pins,r:direct?null:pins.r}});
  const solution=TwinTargets.solve(pins,r,direct);
  return {direct,pins,settings,r,solution,link:url+encode(direct,pins,settings)};
}
function correction(v){return v+Math.log(v/1024)-0.25;}
// Scope follows each calculation into worksheet rows, detail cards,
// local agent responses and sweeps. No assumption is silently licensed.
const families=[
 ['E1 E2 E3 E4 E5','Brun','Finite weighted sums use the tabulated counts and endpoints. A tail estimate is an extra premise for a full upper bound.'],
 ['E6 E7 E8 E9 E10 E11 E12 E13 E14 E15 I1','recurrence','Transferring a pattern to recurrent gaps needs the stated prime-pattern theorem for that configuration.'],
 ['E16 E17 E18 I10 I12 I21','weights','Same sieve weights, normalization and error allowances required. A numerical budget cannot prove an upper bound on actual weight.'],
 ['E19 E20 E21 E22 E23 E25 I14','supply','Use the cited analytic premises with the same weights, factor cutoff and scale. Edited values are hypotheses.'],
 ['E24 I15 I16','screening','Counts composite partners that pass the specified tests inside the restricted pool. Gives no lower bound on passes.'],
 ['E26 E27 E28','all composites','Applies to all tested integers, not just partners in the restricted population.'],
 ['I2 I3 I4 I5 I6 I7 I8 I9 I19','gap contradiction','Requires the progression estimate and eventual absence of consecutive prime gaps ≤ 154.'],
 ['I11 I13 I20','residues','Use the given 34 marks and a common progression. Trial prices need separate proof at arbitrarily late scales.'],
 ['I17 I18','transfer','Use the specified finite range, test and decomposition into disjoint windows.']
];
const specific={
 E5:'The number of pairs alone does not determine the reciprocal sum.',
 E7:'A 166-integer counterexample and a sufficient length of 181 are proved. No selection theorem below 181 is used as established.',
 E9:'The 50-mark theorem guarantees a multiple of 6a through 510a. The sharper limit of 324a uses the 34-mark estimate.',
 E8:'Lean proves the 50-mark count. The 34-mark calculation uses Song and Yue’s weighted prime estimate. Trial lists below 181 also need a new selection proof.',
 E19:'The marked modulus must have the stated factorization and weights. This result does not certify the new rough-partner estimates.',
 E20:'The primary upper calculation uses the larger pair saving and K on switched products. A separate comparison at Li’s coefficient uses the same saving. Both require estimates on prime sums.',
 E21:'This calculation credits the removed six-factor region at Li’s coefficient. It needs six component bounds and estimates for single factors, remaining products and three-prime products.',
 E22:'A derived retained floor requires both E21 and the matching exclusion price for r⁴ ≤ q³.',
 E23:'Uses a distinct cutoff. A rejection count for one retained set cannot be reused with a different denominator.',
 E25:'The conjecture is open. A positive worksheet result still requires a proof of the estimates on the same unbounded sequence.',
 I1:'Finite property of the admissible marks. It alone makes no statement about the supply of primes.',
 I4:'Requires the progression estimate and eventual absence of consecutive prime gaps ≤ 154. Changing the cutoff keeps both hypotheses.',
 I13:'The finite raw count and the asymptotic sieve bound are different quantities. One price must apply to the same starts.',
 I14:'The multiplier concerns the window method before rejections. It has no role in a direct comparison.',
 I16:'The menu grows with the input size. Two-base rejection rates need separate justification for this menu.',
 I17:'The displayed finite ratio applies at the stated scale. It is not an asymptotic loss rate.',
 I19:'Assumes the progression scores and eventual absence of gaps ≤ 154. Fix the repetition count before choosing a sufficiently late interval.',
 I20:'The leading coefficient omits boundary costs. It is not a finite improvement factor.'
};
const scopeById={};
for(const [ids,family,scope] of families)
  for(const id of ids.split(' '))scopeById[id]={family,assumptions:specific[id]||scope};
function context(id,r){
  const row=TWIN_DATA.rows[id],s=r?.s??inputs;
  let title=row.title,about=row.about;
  if(id==='E8'||id==='I4')title=(id==='E8'?'Distinct sizes':'Recurring sizes')+' through '+commas(String(s.cut));
  if(id==='E8')about='Lean proves at least '+(r?commas(String(r.fordSizes)):'3,509')+' distinct prime gap sizes immediately after arbitrarily long gaps through this cutoff. The higher figure uses 34 marks and needs a weighted prime estimate.';
  if(id==='E9'){
    title='Gap divisible by '+commas(String(6*s.scale));
    if(r)about='At least one such gap through '+commas(String(r.provenSix))+' occurs immediately after arbitrarily long gaps. The smaller limit of '+commas(String(r.rates.E9))+' uses the 34-shift estimate.';
  }
  let status='reference';
  if(r&&Object.hasOwn(r.rates,id))status='calculation';
  if(['I2','I3','I4','I5','I6','I7','I8','I9','I19'].includes(id))status='conditional';
  if((id==='E7'||id==='E8')&&s.list<181)status='unproved selection';
  if(['E22','E23','E20','E21'].includes(id))status='requires analytic inputs';
  if(['E1','E3','E4','E5'].includes(id))status='cited data';
  if(id==='E2')status='data and series';
  if(['E8','E9'].includes(id) && status!=='unproved selection')status='proved and conditional';
  if(['E10','E11','E12','E13','E14','E15'].includes(id))status='recurrence conditional';
  if(['E16','E17','E18','I10','I21'].includes(id))status='formula only';
  if(id==='E25')status='open';
  if(id==='I13')status='finite trial';
  return {title,about,status,...scopeById[id]};
}
globalThis.TwinScenario={context,axes,keys,plus,only,parse,encode,decode,evaluate,correction,url};
})();
