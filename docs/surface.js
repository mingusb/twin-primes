/* A complete list for the two count tables, in Calculator.Surface.forms
   order. Use the independent constructive optimizer as a runtime cross-check.
   Fractions never pass through a floating-point conversion. */
(()=>{
'use strict';
const {q}=Twin,one=q(1),zero=q(0);
const slots=['Ah','Ad','Af','As','Aw','Bh','Bd','Bf','Bs','Bw','n'];
const labels={
  Ah:'A survivors',Ad:'A triples',Af:'A far share',As:'A signed share',Aw:'A score',
  Bh:'B survivors',Bd:'B triples',Bf:'B far share',Bs:'B signed share',Bw:'B score',
  n:'close products'
};
function catalog({A:a,B:b}){
  const af=one.sub(a.f??one), bf=one.sub(b.f??one);
  const x=a.h.sub(a.d),y=b.h.sub(a.d),z=b.h.sub(b.d),u=af.mul(x);
  const results=[];
  function add(test,source,names,v,goal) {
    const required=Array.from(new Set(names.split(' ').filter(Boolean)));
    const mask=required.reduce((m,k)=>{
      if(!slots.includes(k))throw Error('Missing premise '+k);
      return m | 1<<slots.indexOf(k);
    },0);
    results.push({id:results.length+1,test,source,required,mask,value:v,goal});
  }
  const p={A:[x,'Ah Ad'],Cross:[y,'Bh Ad'],B:[z,'Bh Bd'],Shared:[u,'Ah Ad Af']};
  for(const [k,v,f,keys] of [['A',a,af,['A','Cross','B']],['B',b,bf,['Cross','B']]]){
    for(const name of keys) {
      const [w,deps]=p[name];
      add(k+' far share',name,deps+' '+k+'f n',v.f==null?null:f.mul(w).sub(a.n),
        w.cmp(a.n)>0?one.sub(a.n.div(w)):null);
    }
  }
  for(const kind of ['signed share','score']) {
    for(const [k,v,triples,rows] of [['A',a,['A'],[['A','A'],['Cross','A'],['B','A']]],
      ['B',b,['A','B'],[['Cross','A'],['B','B'],['Shared','A'],['Shared','B']]]]){
      if(kind==='score')for(const letter of triples) {
        const d=letter==='A'?a.d:b.d;
        add(k+' score','Only '+letter+' triple cap',letter+'d '+k+'w',
          v.w==null?null:zero.sub(d).sub(v.w).div(9),zero.sub(d));
      }
      for(const [name,letter] of rows) {
        const d=letter==='A'?a.d:b.d, [w,deps]=p[name];
        const source=name+' · '+letter+' triple cap';
        if(kind==='signed share'){
          // For s=-1 the last coefficient vanishes exactly.
          const dep=v.s?.cmp(-1)===0?'':' '+letter+'d';
          add(k+' '+kind,source,deps+' '+k+'s'+dep,v.s==null?null:
            one.sub(v.s).mul(w).sub(one.add(v.s).mul(d)).div(2),
            w.cmp(0)>0?w.sub(d).div(w.add(d)):null);
        }else{
          add(k+' score',source,deps+' '+letter+'d '+k+'w',v.w==null?null:
            w.mul(3).sub(d).sub(v.w).div(12),w.mul(3).sub(d));
        }
      }
    }
  }
  return results;
}
function inspect(z){
  const forms=catalog(z.values);
  const maximum=forms.reduce((m,g)=>g.value==null?m:m.max(g.value),zero);
  if(forms.length!==22||maximum.cmp(z.minimum))throw Error('The expanded and constructive bounds disagree.');
  const positive=forms.filter(g=>g.value?.cmp(0)>0);
  const decisive=positive.filter(g=>!g.value.cmp(maximum)).map(g=>g.id);
  return {status:z.status,maximum,forms,decisive,positive:positive.map(g=>g.id)};
}
// With H removed, use 0. With D or N removed, the corresponding upper
// bound can be made arbitrarily large. See surface.md for endpoint cases.
// Every subset is represented, including duplicate subsets of missing inputs.
function sweep(z){
  const overview=inspect(z),coeff=overview.forms.filter(x=>x.value?.cmp(0)>0);
  const live=slots.reduce((s,k,i)=>s|(k==='n'||z.values[k[0]][k[1]]!=null?1<<i:0),0);
  const total=1<<slots.length,values=new Array(total);
  let allowsZero=0,positive=0,conflict=0,distinct=0;
  const minimal=[];
  for(let bits=0;bits<total;bits++){
    let t=zero;
    for(const e of coeff)if((bits&e.mask)===e.mask&&t.cmp(e.value)<0)t=e.value;
    values[bits]=t;
    if(bits&~live)continue;
    distinct++;
    if(!t.n){allowsZero++;continue;}
    if(t.cmp(z.cap)>0){conflict++;continue;}
    positive++;
    let essential=true;
    for(let m=bits;m;m&=m-1)if(values[bits^(m&-m)].n){essential=false;break;}
    if(essential)minimal.push({bits,needs:slots.filter((_,j)=>bits>>j&1),floor:t,
      via:coeff.filter(e=>(e.mask&bits)===e.mask).map(e=>e.id)});
  }
  if(values[total-1].cmp(z.minimum))throw Error('Premise search disagrees with exact table.');
  return {total,distinct,allowsZero,positive,conflict,minimal,values};
}
// Different m require different rejection estimates. Never transfer the
// same numerical cap unchanged between normalization units.
function rejection(run,m,R=null){
  if(!Number.isInteger(m)||m<1)throw Error('The multiplier must be a positive integer.');
  const top=run.cap,h=run.amount,c=run.keep;
  const limit=c.mul(m), lower=h.sub(TwinTargets.feeLo).sub(top).mul(m).max(0);
  const outer=h.sub(TwinTargets.fee).sub(top).mul(m).max(0);
  const fixed=R!=null, t=fixed?q(R):null;
  const status=(fee,low,inside)=>{
    const left=h.sub(fee);
    if(c.cmp(0)<=0||(inside?c.cmp(left)>0:c.cmp(left)>=0)||low.cmp(limit)>=0)return false;
    return !fixed||t.cmp(low)>0&&t.cmp(limit)<0;
  };
  const ok=status(TwinTargets.fee,lower,true),possible=status(TwinTargets.feeLo,outer,false);
  const window=m>1&&m<=16?Twin.F.headroom(m,top,c):null;
  return {m,limit,lower,window,normalizedCap:c,normalizedTrial:fixed?t.div(m):null,
    fits:ok?true:possible?null:false,fixed,slack:fixed?limit.sub(t):null};
}
globalThis.TwinSurface={slots,labels,catalog,inspect,sweep,rejection};
})();
