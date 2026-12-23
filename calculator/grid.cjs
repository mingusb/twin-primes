/* Index arithmetic from Grid.lean. Integers in the address space are BigInts.
   Every point can be reached directly, without iterating over earlier points. */
'use strict';
for(const x of ['data','engine','solver','scenario','research','joint','surface'])require('../docs/'+x+'.js');
const {axes}=TwinScenario,keys=Object.keys(axes),letters='0123456789./-';
const controls=keys.map(k=>{const [,lo,hi,step]=axes[k];return BigInt(1+(hi-lo)/step)});
const total=widths=>widths.reduce((p,w)=>p*w,1n);
function rank(widths,values){
  if(widths.length!==values.length)throw RangeError('Wrong coordinate count');
  return values.reduce((i,d,j)=>{
    const n=BigInt(d);
    if(n<0n||n>=widths[j])throw RangeError('Invalid digit at '+j);
    return i*widths[j]+n;
  },0n);
}
function unrank(widths,i){
  if(typeof i!=='bigint'||i<0n)throw RangeError('Use a nonnegative BigInt');
  const a=new Array(widths.length);
  for(let j=widths.length-1;j>=0;j--){a[j]=i%widths[j];i/=widths[j];}
  if(i)throw RangeError('Index exceeds grid');
  return a;
}
function* range(widths,start=0n,end=total(widths)){
  if(start<0n||end>total(widths)||end<start)throw RangeError('Invalid interval');
  for(let i=start;i<end;i++)yield [i,unrank(widths,i)];
}
const words=w=>(13n**BigInt(w+1)-1n)/12n;
function encodeWord(text){
  let x=0n;
  for(let j=text.length-1;j>=0;j--){
    const d=letters.indexOf(text[j]);
    if(d<0)throw Error('Unsupported numeric text');
    x=13n*x+1n+BigInt(d);
  }
  return x;
}
function decodeWord(code){
  if(code<0n)throw RangeError('Invalid word');
  let text='';
  while(code){code--;text+=letters[Number(code%13n)];code/=13n;}
  return text;
}
const bounds=TwinResearch.inputs,second=TwinJoint.keys;
const fields=['a','l','c','windowR','directR',...bounds.map(k=>'A'+k),...second.map(k=>'B'+k),'Cerror','Cd','Cf','Cs','Cw','Cmiddle'];
// The two methods have separate R fields. The multiplier pin is absent
// or an integer 2..16. A blank typed field means no typed override.
const full=[...controls,2n,16n,...fields.map((_,i)=>words(i<5?2048:200))];
function digits(inputs={}){
  TwinScenario.parse({inputs});
  return keys.map(k=>((inputs[k]??Twin.inputs[k])-axes[k][1])/axes[k][3]);
}
function fromDigits(ds){
  return Object.fromEntries(keys.map((k,i)=>[k,axes[k][1]+axes[k][3]*Number(ds[i])]));
}
const rankSliders=inputs=>rank(controls,digits(inputs));
const decodeSliders=index=>fromDigits(unrank(controls,index));
function validate(o){
  TwinScenario.only(o,['inputs','method','pinnedM',...fields]);
  TwinScenario.parse({inputs:o.inputs??{},method:o.method});
  if(o.pinnedM!=null&&(!Number.isInteger(o.pinnedM)||o.pinnedM<2||o.pinnedM>16))throw RangeError('Multiplier pin');
  const a={},b={},c={};
  for(const key of fields){
    if(o[key]==null||o[key]==='')continue;
    const s=String(o[key]).trim().replace(/^−/,'-');
    if(!s)throw RangeError('Empty entry');
    if(key.startsWith('A'))a[key.slice(1)]=s;
    else if(key.startsWith('B'))b[key.slice(1)]=s;
    else if(key==='Cmiddle'){
      if(!/^(?:[0-9]|10)$/.test(s))throw RangeError('13/50 menu index');
      c.middle=Number(s);
    }
    else if(key.startsWith('C'))c[key.slice(1)]=s;
    else TwinTargets.read(key.endsWith('R')?'r':key,s);
  }
  TwinResearch.read(a);
  TwinJoint.valid(b);
  TwinJoint.validThird(c);
  return {a,b,c};
}
function address(o){
  validate(o);
  return rank(full,[...digits(o.inputs),o.method==='direct'?1:0,o.pinnedM?o.pinnedM-1:0,
    ...fields.map(k=>encodeWord(String(o[k]??'').trim().replace(/^−/,'-')))]);
}
function rawAt(index){
  const z=unrank(full,index),out={inputs:fromDigits(z),method:z[keys.length]?'direct':'window'};
  if(z[keys.length+1])out.pinnedM=Number(z[keys.length+1])+1;
  fields.forEach((k,j)=>{const s=decodeWord(z[keys.length+2+j]);if(s)out[k]=s;});
  return out;
}
function at(index){const o=rawAt(index);validate(o);return o;}
function* entries(first=0n,end=total(full)){
  for(const [id] of range(full,first,end)){
    const x=rawAt(id);
    try{validate(x)}catch{continue;}
    yield [id,x];
  }
}
function evaluate(o){
  const {a,b,c}=validate(o);
  const pins={};
  for(const k of ['a','l','c'])if(o[k]!=null&&o[k]!=='')pins[k]=o[k];
  if(o.method!=='direct'&&o.pinnedM)pins.m=o.pinnedM;
  const r=o.method==='direct'?o.directR:o.windowR;
  if(r!=null&&r!=='')pins.r=r;
  const inputs={...o.inputs};
  // The UI distinguishes an unpinned zero tick from explicitly pinning R=0.
  if(inputs.loss===0)delete inputs.loss;
  const z=TwinScenario.evaluate({inputs,method:o.method,pins});
  const joint=TwinJoint.solve(a,b,z.r.cap);
  return {worksheet:z,filters:joint,checks:TwinSurface.inspect(joint),levels:TwinJoint.levels(joint,c)};
}
module.exports={controls,total,rank,unrank,range,words,encodeWord,decodeWord,fields,full,
  rankSliders,decodeSliders,address,at,entries,evaluate};
if(require.main===module){
  const [method,text]=process.argv.slice(2);
  const output=method==='address'?address(JSON.parse(text)):method==='at'?at(BigInt(text)):
    method==='slider'?decodeSliders(BigInt(text)):method==='rank'?rankSliders(JSON.parse(text)):
    method==='run'?evaluate(at(BigInt(text))):{sliders:total(controls),fields};
  console.log(JSON.stringify(output,(k,v)=>v instanceof Twin.Q||typeof v==='bigint'?String(v):v,2));
}
