/* Exact rationals for the Lean arithmetic. A wall-clock measurement or a
   floating-point plotting coordinate never participates in a comparison. */
(() => {
  'use strict';
  const data = globalThis.TWIN_DATA;
  function gcd(a,b) { a = a<0n ? -a : a; while(b) [a,b]=[b,a%b]; return a; }
  class Q {
    constructor(n,d=1n) {
      if (!d) throw new RangeError('Zero denominator');
      if (d<0n) { n=-n; d=-d; }
      const g=d===1n?1n:gcd(n,d);
      this.n=n/g; this.d=d/g;
    }
    add(x) { x=q(x); return new Q(this.n*x.d+x.n*this.d,this.d*x.d); }
    sub(x) { x=q(x); return new Q(this.n*x.d-x.n*this.d,this.d*x.d); }
    mul(x) { x=q(x); return new Q(this.n*x.n,this.d*x.d); }
    div(x) { x=q(x); return new Q(this.n*x.d,this.d*x.n); }
    pow(i) { i=q(i).integer(); if (i<0n || i>32768n) throw RangeError('Exponent out of range'); return new Q(this.n**i,this.d**i); }
    cmp(x) { x=q(x); const z=this.n*x.d-x.n*this.d; return z>0n?1:z<0n?-1:0; }
    min(x) { return this.cmp(x)<=0?this:q(x); }
    max(x) { return this.cmp(x)>=0?this:q(x); }
    floor() { return new Q(this.n>=0n?this.n/this.d:(this.n-this.d+1n)/this.d); }
    ceil() { return this.mul(-1).floor().mul(-1); }
    integer() { if(this.d!==1n) throw new RangeError('Integer required'); return this.n; }
    round(k=0,dir='nearest') {
      const scale=10n**BigInt(k);
      const v=this.mul(scale);
      const r=dir==='up'?v.ceil():dir==='down'?v.floor():v.add('0.5').floor();
      return new Q(r.n,scale);
    }
    str(k=0,dir='nearest') {
      const r=this.round(k,dir), v=r.n*(10n**BigInt(k)/r.d);
      const s=(v<0n?-v:v).toString().padStart(k+1,'0');
      return (v<0n?'−':'')+(k?s.slice(0,-k)+'.'+s.slice(-k):s);
    }
    // Exact scientific notation, even if neither integer fits a double.
    scientific() {
      if(!this.n)return {mantissa:this,power:0};
      const magnitude=this.n<0n?-this.n:this.n;
      let power=String(magnitude).length-String(this.d).length;
      const unit=power>=0?new Q(10n**BigInt(power)):new Q(1n,10n**BigInt(-power));
      let mantissa=this.div(unit);
      if(magnitude*unit.d<this.d*unit.n){mantissa=mantissa.mul(10);power--;}
      return {mantissa,power};
    }
    num() {
      const a=Number(this.n),b=Number(this.d);
      if(Number.isFinite(a)&&Number.isFinite(b))return a/b;
      const {mantissa,power}=this.scientific();
      return Number(mantissa.str(17).replace('−','-')+'e'+power);
    }
    toString() { return String(this.n)+(this.d===1n?'':'/'+this.d); }
  }
  function q(v) {
    if(v instanceof Q) return v;
    if(typeof v==='bigint') return new Q(v);
    if(typeof v==='number' && !Number.isSafeInteger(v)) throw RangeError('Use decimal text for noninteger inputs');
    const s=String(v).trim();
    if(s.length>2048) throw RangeError('Input too long');
    if(s.includes('/')) { const a=s.split('/'); if(a.length!==2) throw RangeError('Invalid fraction'); return q(a[0]).div(q(a[1])); }
    const a=/^([+-]?)(\d*)(?:\.(\d*))?(?:[Ee]([+-]?\d+))?$/.exec(s);
    if(!a||!(a[2]||a[3])) throw RangeError('Enter a decimal number');
    const power=Number(a[4]||0)-(a[3]||'').length;
    if(Math.abs(power)>1024) throw RangeError('Exponent too large');
    const n=BigInt(a[2]+(a[3]||''))*(a[1]==='-'?-1n:1n);
    return power>=0?new Q(n*10n**BigInt(power)):new Q(n,10n**BigInt(-power));
  }
  const binary={
    '+':(x,y)=>x.add(y), '-':(x,y)=>x.sub(y), '*':(x,y)=>x.mul(y),
    '/':(x,y)=>x.div(y), '^':(x,y)=>x.pow(y), min:(x,y)=>x.min(y), max:(x,y)=>x.max(y),
    monus:(x,y)=>x.sub(y).max(0),floorDiv:(x,y)=>x.div(y).floor(),
    '%':(x,y)=>q(x.integer()%y.integer())
  };
  function compile(node,n) {
    const [op,a,b]=node;
    if(op==='arg') { const i=n-1-Number(a); if(i<0||i>=n) throw Error('Missing argument'); return v=>v[i]; }
    if(op==='num'||op==='decimal') { const c=q(a+(op==='num'?'':'e'+b)); return ()=>c; }
    if(!Object.hasOwn(binary,op)) throw Error('Unknown Lean operator '+op);
    const f=compile(a,n),g=compile(b,n),h=binary[op];
    return v=>h(f(v),g(v));
  }
  const F={};
  for(const [name,{args,body}] of Object.entries(data.expressions)) {
    const id=name==='Calculator.LateWindow.room'?'lateRoom':name.split('.').pop(),fn=compile(body,args.length);
    if(id in F) throw Error('Duplicate operator '+id);
    F[id]=(...v)=>{ if(v.length!==args.length) throw Error('Bad arity '+id);return fn(v.map(q)); };
  }
  // The old finite estimate remains available for reproducing earlier sessions.
  const finite=Object.freeze({...F});
  Object.assign(F, {gain:F.gainLate,headroom:F.lateRoom,needScale:F.scaleLate,
    needCap:F.capLate,needSupply:F.supplyLate,score:F.liveScore,margin:F.liveMass,
    pool:F.livePool,floorP:F.liveP,capOld:F.liveOld,capNew:F.liveNew});
  const safeBudget=(p,d)=>F.pairBudget(p,d,F.price(),F.tol()).mul(1000000).mul(100000000).ceil().sub(1).div(100000000);
  const inputs={
    exp:22,stages:24,price:12,radius:156,k:1,pcap:4,tcap:3,twins:0,scoreChange:0,weightChange:0,
    m:10,credits:100,credit3:100,ceilingShift:0,loss:0,cut:1000000,list:181,bulk:6,scale:1,
    overlap:100,tail:0,width:100,j:15,errors:20,debit:5,v:4096
  };
  const wheel=[[0,1,String(F.qstep()),'1'],...data.wheel].map(([p,t,a,b])=>({p,t,q:q(a),r:q(b)}));
  const M=q(151).pow(280);
  const tableMemo=new Map();
  function wheelValues(exp) {
    if(tableMemo.has(exp)) return tableMemo.get(exp);
    const x=q(10).pow(exp);
    // Calculator.Interval.block_bound. For each residue through 43
    // the next five primes are tested together on blocks of 10,471 places.
    const joint=wheel[3].r.mul(225).mul(x.div(wheel[3].q.mul(10471)).ceil());
    let min=null, index=0;
    const values=wheel.map((w,i)=>{
      // For Z=151 the >156 product is empty. The finiteFee includes both the
      // trivial number of slots and the complete large-prime remainder.
      const val=F.finiteFee(x,w.q,w.r,1,M);
      if(!min||val.cmp(min)<0){min=val;index=i;}
      const block=w.p>=67?joint:null, usesBlock=!!block&&block.cmp(min)<0;
      return {...w,val,min,index,block,usesBlock,retained:usesBlock?block:min,ratio:w.q.div(w.r).div(F.qstep())};
    });
    tableMemo.set(exp,values); return values;
  }
  const refined=data.refinements;
  // Both paths use the expanded six-factor integral. The second path
  // additionally needs a bound on the triple sum before subtraction.
  function paperRoute(mode='prime') {
    if(!['prime','both'].includes(mode))throw RangeError('Unknown paper comparison.');
    const j=mode==='prime'?F.directTripleCredit():F.denseJ();
    const a=F.groupCredit('0.00147003');
    const l=F.fullPool(F.K(),F.bothSixCredits(),j).round(15,'down');
    const c=l.sub(F.debitHi()).round(15,'down');
    const narrow=F.keep(l,F.K(),F.liveStrip()).round(15,'down');
    const gap9=F.missingAtNine(a,c);
    return {mode,a,l,c,narrow,gap9,head10:F.headroom(10,a,c),credit:j,
      provenInputs:false};
  }
  function run(settings={}) {
    const s={...inputs,...settings},x=q(10).pow(s.exp),W=wheelValues(s.exp);
    if(!Number.isSafeInteger(s.width)||s.width<1)throw Error('An exact finite twin sum through 10¹⁹ cannot equal the fixed decimal endpoint. The term 1/3 occurs only once.');
    if(!Number.isSafeInteger(s.list)||s.list<167)throw Error('A certified 166-integer counterexample rules out a universal list length below 167.');
    const certifiedSizes=F.sizes34(s.cut).max(F.density(s.cut,181)),trialSizes=F.density(s.cut,s.list);
    const provenSix=F.six(s.scale,85);
    const fordSizes=F.sizes50(s.cut).max(F.density(s.cut,291)),formerSizes=F.density(s.cut,295);
    const selected=W[s.stages],winner=W[selected.index],seats=F.seats(x,s.radius);
    // This finite example uses only P,T ≤ x, V ≥ 0. Estimates are about
    // one residue class. The separate small synthetic example has its own P,T,V.
    const room=F.repeatRoom(x,x,0,s.k);
    const slots=F.ceiling(x,x,0,s.k,x,s.radius,selected.retained);
    const bill=slots.mul(s.price).div(1000000);
    const count=q(591387840).mul(s.k);
    const short=F.openSlots(75276,591387840,s.k),reserve=F.reserve(75276,591387840,s.k);
    const P=q(s.pcap).mul(1000000000),T=q(s.tcap).mul(1000000000),V=q(s.twins).mul(1000000);
    const viaT=T.sub(short).add(1).sub(V),viaP=P.sub(reserve).sub(V);
    const residual=F.repeatRoom(T,P,V,s.k);
    const prime=F.floorP().add(q(s.scoreChange).div(10000000));
    const cost=F.capNew().add(q(s.weightChange).div(10000000));
    const old=F.score(prime,F.capOld()),adjust=F.score(prime,cost),mass=F.margin(prime,cost,F.price());
    const safeMass=mass.round(6,'down'),smooth=safeBudget(prime,cost);
    const maxPrice=smooth.div(slots);
    const trace=q('5502.96253'),multiple=trace.div(safeMass);
    const trial=s.assume||{};
    // The default credits the removed six-factor region at Li's price.
    // E21 bills the triple region at K. Both are hypotheses on prime sums.
    const six=F.liveC().mul(s.credits).div(100),three=F.denseJ().mul(s.credit3).div(100);
    const supply=F.fullPool(F.K(),F.earnedSix(six),three).round(15,'down');
    const amount=trial.l!=null?q(trial.l):supply;
    const intersection=F.crossing(F.K(),three);
    const priced=supply;
    const matchedKeep=priced.sub(F.debitHi()).max(0).round(15,'down');
    // The original mesh certificate rounds E23 to 14 places. Paper presets
    // and explicit supply inputs use the newer 15-place lower enclosure.
    const matchedNarrow=F.keep(priced,F.K(),F.liveStrip()).max(0).round(14,'down');
    const cap=trial.a!=null?q(trial.a):F.upper(F.K(),F.livePair().add(F.liveCorrection())).round(18,'up').add(q(s.ceilingShift).div(10000));
    const keep=trial.c!=null?q(trial.c):amount.sub(F.debitHi()).max(0).round(15,'down');
    const narrow=trial.l==null?matchedNarrow:F.keep(amount,F.K(),F.liveStrip()).max(0).round(15,'down');
    // Same E22 input on a different set of E20 premises. No ceiling-shift
    // slider or override on this independent reference calculation.
    const alternateCap=F.fullLi(F.liveCorrection());
    const alternateHead=F.headroom(s.m,alternateCap,keep);
    const matchedHead=F.headroom(s.m,alternateCap,matchedKeep);
    const groupBase=F.groupCredit(0),groupSigned=F.groupCredit('0.00147003');
    const groupHead=F.headroom(s.m,groupBase,keep),signedHead=F.headroom(s.m,groupSigned,keep);
    const head=F.headroom(s.m,cap,keep),trialLoss=trial.r!=null?q(trial.r):q(s.loss).div(1000);
    const remaining=head.sub(trialLoss);
    const multiplier=Array.from({length:15},(_,i)=>i+2).find(i=>F.headroom(i,cap,keep).cmp(0)>0)??null;
    const possible=keep.n?cap.div(keep).floor().add(1).max(2):null;
    const minKeep=F.needSupply(s.m,cap,0);
    const lo=F.left19(),hi=F.right19();
    const top=lo.add(F.width(lo,hi).mul(s.width).div(100));
    const overlap=F.directDiscount().mul(s.overlap).div(100);
    const tail=q('.2344526767').add(q(s.tail).div(1000000));
    const sum=F.full(top,overlap,tail);
    const loss=F.originalLoss(old.round(8,'down'));
    const rates={E1:lo,E2:sum,E3:top.sub(overlap),E4:top.sub(lo),E7:q(s.list),
      E8:trialSizes.max(certifiedSizes),E9:F.six(s.scale,54),E16:old,E17:adjust,E18:loss,
      E20:cap,E21:amount,E22:keep,E23:narrow,I2:q(s.bulk),I4:F.spectrum(s.cut,s.bulk),
      I5:q(75276),I6:q(591387840),I7:short,I8:count,I9:reserve,I10:safeMass,
      I11:seats,I12:multiple,I13:selected.retained,I14:multiplier==null?null:q(multiplier),I15:F.falsePartners(s.j),
      I17:F.check2(),I18:F.packed(s.errors,s.debit),I19:q(s.k),I20:selected.ratio,I21:smooth};
    return {s,x,W,selected,winner,certifiedSizes,trialSizes,fordSizes,provenSix,formerSizes,groupBase,groupSigned,groupHead,signedHead,alternateCap,alternateHead,matchedHead,matchedKeep,matchedNarrow,intersection,supply,seats,room,slots,maxPrice,bill,budget:smooth,smooth,count,short,reserve,
      P,T,V,viaT,viaP,residual,prime,cost,old,adjust,mass,safeMass,trace,multiple,amount,cap,keep,narrow,
      head,remaining,trialLoss,multiplier,possible,minKeep,lo,hi,top,overlap,tail,sum,loss,rates};
  }
  // Separate from the width experiment. This is the absolute-error model
  // in CertifiedSignals.lower_display and the one-sided upper_display.
  // BrunDigits.lean and BrunDigitOpt.lean. Independent closed intervals.
  // Use the same middle cumulative sum for both decades.
  function digitCosts(digits){
    const {reported,high,low,mass}=data.positions;
    if(!Array.isArray(digits)||digits.length!==3)
      throw RangeError('Supply three precision values.');
    const intervals=reported.map((v,i)=>{
      const k=digits[i];
      if(!Number.isSafeInteger(k)||k<0||k>v.length)
        throw RangeError('Each digit count must be between zero and its total length.');
      const step=10n**BigInt(v.length-k), first=(BigInt(v)/step)*step;
      return [q(first),q(first+step)];
    });
    const tax=([u,v],i)=>{
      const a=intervals[0][i],b=intervals[1][1-i],c=intervals[2][1-i];
      return b.sub(a).sub(mass[0]).div(q(u).pow(2))
        .add(c.sub(b).sub(mass[1]).div(q(v).pow(2))).mul(10n**18n);
    };
    return {debit:tax(low,0),upperDebit:tax(high,1).mul(-1)};
  }
  function census({a=0,b=0,ends=false,four=false,digits=null,extension='blocks',pairs='41389777370',tailModel='product'}={}) {
    const read=x=>{
      if((typeof x==='number'&&!Number.isSafeInteger(x))||!['number','string'].includes(typeof x)||!/^(0|[1-9]\d{0,39})$/.test(String(x)))
        throw RangeError('Use nonnegative whole numbers of pairs, up to 40 digits.');
      return q(x);
    };
    if(typeof ends!=='boolean'||typeof four!=='boolean')throw Error('ends and four must be Boolean.');
    const d=read(a),e=read(b),weighted=F.drift(d,e);
    const start=four?'1.83470066944120276':'1.834700669441';
    const {debit,upperDebit}=digits===null?{debit:q(0),upperDebit:null}:digitCosts(digits);
    const cost=F.chargeDrift(weighted,ends?0:weighted).add(debit);
    const fullHigh=digits===null||weighted.cmp(0)!==0?null:
      q('1.841558960942748296898273594209').add('.2344526767').add(upperDebit.div(10n**18n));
    const low=F.lowerDrift(start,cost);
    const high=F.upperDrift('1.834700669442','.2344526767',d,e);
    const lower=low.sub('1.84180169704896'),upper=q('2.0760116452').sub(high);
    const tighter=q('2.07601164223').sub(high);
    // ceil(x) - 1 handles strict cutoffs even when x is integral.
    const lowerCut=F.lowerDrift(start,debit).sub('1.84180169704896').mul(10n**18n)
      .div(F.chargeDrift(1,ends?0:1)).ceil().sub(1);
    const cut=x=>q(x).sub(F.upperDrift('1.834700669442','.2344526767',0,0))
      .mul(5n*99999999999999999n).ceil().sub(1);
    // Independent, one-sided tests. These require no position sums.
    // A choice of tail never changes the simultaneous finite-prefix test.
    if(!['blocks','total','none'].includes(extension))throw RangeError('Choose blocks, total or none.');
    if(!['prior','integral','product'].includes(tailModel))throw RangeError('Choose prior, integral or product.');
    const assumedPairs=extension==='blocks'?q(41389777370):extension==='total'?read(pairs):q(0);
    if(assumedPairs.cmp(60000000000000)>0)throw RangeError('The extension spans 60,000,000,000,000 positions.');
    const credit=extension==='blocks'?F.beyondBlock():F.pricePairs(assumedPairs);
    const price=({prior:F.priorTail,integral:F.integralTail,product:F.productTail})[tailModel]();
    const blockLower=F.reportedConstant(credit,weighted),blockUpper=F.priceUpper(price,weighted);
    const noPositionCut=F.reportedConstant(credit,0).sub('1.84180169704896').mul(5n*10n**17n).ceil().sub(1);
    const newUpperCut=q('2.0760116452').sub(F.priceUpper(price,0)).mul(5n*99999999999999999n).ceil().sub(1);
    const byPosition=digits===null&&weighted.cmp(0)===0&&extension==='blocks';
    const exactLower=byPosition?F.fullLower(credit):null,exactUpper=byPosition?F.fullUpper(price):null;
    return {extension,tailModel,assumedPairs,credit,price,blockLower,blockUpper,noPositionCut,newUpperCut,exactLower,exactUpper,
      beatsLow:blockLower.cmp('1.84180169704896')>0,beatsHigh:blockUpper.cmp('2.0760116452')<0,
      a:d,b:e,ends,four,digits,debit,upperDebit,fullHigh,weighted,cost,low,high,lower,upper,tighter,lowerCut,
      upperCut:cut('2.0760116452'),tighterCut:cut('2.07601164223'),
      passes:{E1:lower.cmp(0)>0,E2:upper.cmp(0)>0,strongerE2:tighter.cmp(0)>0,positionE2:fullHigh===null?null:fullHigh.cmp('2.07601163765')<0},
      provedInputs:false};
  }
  globalThis.Twin={census,paperRoute,Q,q,F,finite,safeBudget,inputs,wheel,run,wheelValues};
})();
