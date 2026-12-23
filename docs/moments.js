/* Twin-prime moment bounds, all arithmetic in exact rationals.
   See research/gap-two/Lift{Plan,Minimax,Seven}.lean and Chen*.lean. */
(() => {
  'use strict';
  const {q}=Twin;
  const one=q(1), two=q(2), half=q('1/2'), zero=q(0);
  const maxOrder=127, triangle=m=>m*(m+1)/2;
  const capacity=m=>two.pow(triangle(m+1));
  function read(x,field) {
    if(typeof x==='string' && (x.length>512 || !/^(?:\d+(?:\.\d*)?|\.\d+)(?:[eE][+-]?\d+|\/[1-9]\d*)?$/.test(x.trim())))
      throw Error(field+' must be a nonnegative decimal or a fraction with a positive integer denominator.');
    if(typeof x!=='string' && !Number.isSafeInteger(x))throw Error('Enter '+field+' exactly as text.');
    const v=q(x);
    if(v.n<0n)throw Error(field+' cannot be negative.');
    return v;
  }
  function checkOrder(m) {
    if(!Number.isSafeInteger(m)||m<1||m>maxOrder||m%2!==1)
      throw Error('Choose an odd order from 1 to '+maxOrder+'.');
  }
  function least(X) {
    let m=1;
    while(capacity(m).cmp(X)<0) {
      if(m>=maxOrder)throw Error('This width exceeds the display range.');
      m+=2;
    }
    return m;
  }
  function amplification(m) {
    let k=one;
    for(let i=1;i<=m;i++){
      const v=two.pow(i);
      k=k.mul(v.add(1)).div(v.sub(1));
    }
    return k;
  }
  function costs(m) {
    checkOrder(m);
    // LiftWorksheet.worksheet 127 is simultaneous over all permitted orders.
    const limit=capacity(m), h=m+1;
    let factorial=one;
    for(let i=2;i<=h;i++) factorial=factorial.mul(i);
    const coefficient=m===1?q('0.326'):
      q('4.04').mul(h+1).div(h).div(factorial).div(limit);
    // ChenRule.trial, with ten pairs at the original sampling rate.
    const singlePairCost=q('0.171624').mul(two.sub(one.div(two.pow(m)))).div(factorial).div(limit);
    const floorCost=prices(m).threshold;
    return {m,sums:h,capacity:limit,coefficient,floorCost,singlePairCost};
  }
  // Copy before eliminating. At level j, column i holds H_j(r/2^i).
  function table(values){
    const steps=[values.slice()];
    for(let j=1;j<values.length;j++){
      const prev=steps.at(-1), v=two.pow(j);
      steps.push(prev.slice(1).map((x,i)=>x.mul(v).sub(prev[i]).div(v.sub(1))));
    }
    return steps;
  }
  // G_j annihilates degrees below j. The difference
  // 2^b G_j(t/2) - G_j(t) is nonpositive from degree b onwards.
  // Every bound [j,b) thus accounts for the entire uninspected tail.
  // See Chen{Difference,Recover,Observations}.lean.
  function rangeCounts(samples,R,error) {
    const m=samples.length-1, end=m+2;
    const bounds=Array.from({length:end},()=>Array(end+1).fill(0n));
    let row=samples,noise=error,lead=one,checks=0,conflict=false;
    for(let j=0;j<=m;j++){
      const power=1n<<BigInt(j);
      if(row.some(v=>v.add(noise).n<0n))conflict=true;
      for(let i=0;i+1<row.length;i++){
        const left=row[i].add(noise),right=row[i+1].sub(noise);
        if(right.n<=0n)continue;
        // Keep the inner loop entirely in integers.
        const scale=lead.d << BigInt(i*j);
        const v=power*right.n*left.d*scale,u=left.n*right.d*scale;
        const den=left.d*right.d*lead.n;
        for(let b=j+1,d=2n;b<=end;b++,d<<=1n){
          checks++;
          const num=d*v-u;
          if(num<=0n)continue;
          const lower=1n+(num-1n)/((d-1n)*den);
          if(lower>bounds[j][b])bounds[j][b]=lower;
        }
      }
      if(j===m)break;
      row=row.slice(1).map((x,i)=>row[i].sub(x.mul(power)));
      noise=noise.mul(1n+power);
      lead=lead.mul(R).mul(2n*power-1n).div(2n*power);
    }
    // ChenGreedy.optimizer. C[b] is the least number forced on [start,b).
    // The differences simultaneously attain all those minima.
    const from=Array.from({length:end},(_,start)=>{
      const C=Array(end+1).fill(0n);
      for(let b=start+1;b<=end;b++){
        for(let j=start;j<b;j++){
          const v=C[j]+bounds[j][b];
          if(v>C[b])C[b]=v;
        }
      }
      return C;
    });
    return {bounds,from,end,checks,conflict};
  }
  // Minimum cost of the compatible suffix under the range bounds.
  // The ratio of consecutive penalties telescopes.
  function refundTerms(info,m) {
    const C=info.from[m+1], terms=[];
    let w=one;
    for(let j=m+1;j<info.end;j++){
      const count=C[j+1]-C[j];
      if(count)terms.push([j,w.mul(count)]);
      const a=1n<<BigInt(j);
      w=w.mul(a-1n).div(a-(1n<<BigInt(m)));
    }
    return terms;
  }
  function refundAt(terms,m,t) {
    if(!terms.length)return zero;
    let s=zero;
    for(const [j,weight] of terms)s=s.add(weight.mul(t.pow(j)));
    return s.div(two.pow(triangle(m)));
  }
  // LiftVariance.variance_cell. Filter a whole interval of prospective counts
  // by one convex quadratic up to a, with all larger counts admitted.
  function varianceWindow(lo,hi,a,b,cap,twiceRate) {
    if(lo.cmp(hi)>0||lo.cmp(a)>=0)return [lo,hi];
    const A=one.sub(twiceRate),B=twiceRate.mul(cap.add(b)).sub(a.mul(2)),C=a.mul(a).sub(twiceRate.mul(cap).mul(b));
    const x=A.n*B.d*C.d,y=B.n*A.d*C.d,z=C.n*A.d*B.d;
    const fits=t=>t*a.d>=a.n || (x*t+y)*t+z<=0n;
    let p=hi.n;
    if(p*a.d<a.n) {
      if(!x)p=y>=0n?lo.n:hi.n;
      else p=q(-y).div(2n*x).round().max(lo).min(hi).n;
    }
    if(!fits(p))return [one,zero];
    let l=lo.n,u=p;
    if(!fits(l))while(l<u){const n=(l+u)/2n;if(fits(n))u=n;else l=n+1n;}
    let w=p,h=hi.n;
    if(!fits(h))while(w<h){const n=(w+h+1n)/2n;if(fits(n))w=n;else h=n-1n;}
    return [q(l),q(h)];
  }
  // LiftOptimal.best uses only the ratio of adjacent increases. Compare
  // integers directly to avoid rounding a ratio across a power of two.
  function choosePair(x,y,z,h,error=zero) {
    x=x.sub(error); y=y.add(error); z=z.sub(error);
    const left=y.sub(x), right=z.sub(y);
    if(left.n<0n || right.add(error.mul(4)).n<0n || right.mul(two.pow(h)).cmp(left)>0)
      return {conflict:true};
    if(right.n<=0n) {
      if(!error.n && !right.n && left.n>0n)return {conflict:true};
      return {bound:z,k:null};
    }
    const A=left.n*right.d, B=right.n*left.d;
    let k=A.toString(2).length-B.toString(2).length;
    if((B<<BigInt(k))>A)k--;
    const power=1n<<BigInt(k);
    if(k<h || A<power*B || A>2n*power*B)throw Error('Incorrect dyadic bracket.');
    // Equivalent to blend(1/power,1/(2*power),x,y,z).
    const bound=z.mul(2n*power*power).sub(y.mul(3n*power)).add(x)
      .div((power-1n)*(2n*power-1n));
    return {bound,k};
  }
  // LiftPopulation.population and rates. If k=floor(log2 X), the
  // product of the starting primes lies between 2^(kP) and 4^X.
  // Use 2.71 < e < 2.72 and 0.693 < log(2) < 0.694. These
  // rational comparisons bound log log X without a floating-point log.
  function envelope(width) {
    const k=width.integer().toString(2).length-1;
    let a=1,b=1;
    while(q('2.72').pow(a+1).cmp(q('0.693').mul(k))<=0)a++;
    while(q('2.71').pow(b).cmp(q('0.694').mul(k+1))<0)b++;
    const high=one.div(2*a).min(width.cmp(256)<0?half:q('3/10'));
    return {k,population:width.div(2).floor().min(width.mul(2).div(k).floor()),
      high,low:one.div(2*b)};
  }
  // A reading is given up to an absolute error. This comparison is
  // between all nonnegative integer histograms with a common size cap.
  // LiftPlan, LiftHide, LiftMinimax and LiftExactSamples.
  function samplePlan(cap,low,high,delta) {
    const inverse=one.div(low), exact=low.cmp(high)===0&&inverse.d===1n;
    const witness=exact?'exact':delta.mul(4).cmp(high)>=0?'rounded':null;
    let sufficient=null,necessary=1,product=one,lastCost=null;
    let charge=high,amplify=one;
    for(let j=0;j<=maxOrder;j++) {
      const step=two.pow(j+1);
      if(witness){
        product=product.mul(one.add(inverse.mul(two.pow(j))));
        const cost=exact?product:product.add(q(j+1).div(2));
        if(cost.cmp(cap)<=0){necessary=j+2;lastCost=cost;}
      }
      if(amplify.mul(delta).add(charge.mul(cap).div(2)).cmp(half)<0){
        sufficient=j+1;break;
      }
      if(!witness&&amplify.mul(delta).cmp(half)>=0)break;
      charge=charge.mul(high).div(step);
      amplify=amplify.mul(step.add(1)).div(step.sub(1));
    }
    if(sufficient!==null&&necessary>sufficient)throw Error('Contradictory measurement certificates.');
    return {necessary,sufficient,minimum:necessary===sufficient?sufficient:null,
      ambiguous:necessary-1,witness:necessary>1?witness:null,collisionCap:lastCost};
  }
  // Verify both sides of the exact collision in LiftExactSamples. Each
  // entry is a number of items of degree j, so element 0 counts twins.
  function collision(n,u) {
    if(!Number.isSafeInteger(n)||n<1||n>maxOrder)throw Error('Invalid length.');
    const U=read(u,'Reciprocal rate').integer();
    if(U<2n)throw Error('Use an integer reciprocal at least 2.');
    const coefficients=[1n];
    for(let i=0;i<n;i++) {
      const weight=U<<BigInt(i);
      coefficients.push(0n);
      for(let j=i+1;j>0;j--)coefficients[j]+=weight*coefficients[j-1];
    }
    const oneTwin=[],zeroTwins=[];
    for(let j=0;j<=n+1;j++){
      const x=q((coefficients[j]??0n)+(coefficients[j-1]??0n));
      oneTwin.push(j%2===0?x:zero);
      zeroTwins.push(j%2===1?x:zero);
    }
    const readAt=(row,d)=>row.reduceRight((v,x)=>v.div(d).add(x),zero);
    const common=d=>{
      const t=readAt(oneTwin,d);
      if(t.cmp(readAt(zeroTwins,d))!==0)throw Error('The two polynomials disagree.');
      return t;
    };
    return {oneTwin,zeroTwins,population:common(1),sums:Array.from({length:n},(_,i)=>common(U<<BigInt(i)))};
  }
  // ChenRecursion.next_term. Each step incorporates one more pair
  // of consecutive factor counts. ChenEnclosure bounds the unseen tail.
  function prices(m,terms=10,scale='1/2') {
    checkOrder(m);
    if(!Number.isSafeInteger(terms)||terms<1||terms>64)throw Error('Choose 1 to 64 overlapping pairs.');
    return series(m,terms,scale);
  }
  function series(m,terms,scale) {
    const t=read(scale,'Scale');
    if(t.n<=0n || String(t.n).length>16 || String(t.d).length>16)
      throw Error('Use a positive scale with up to 16 digits in numerator and denominator.');
    const block=1n<<BigInt(m);
    let f=1n;
    for(let j=2n;j<=BigInt(m);j++)f*=j;
    let u=q('0.34325').mul(t.pow(m+1)).div(1n<<BigInt(triangle(m))).div(f);
    const pairedCredit=u;
    let threshold=zero;
    for(let i=0;i<=terms;i++){
      const j=m+1+i,a=1n<<BigInt(j);
      u=u.mul(t).mul(a-1n).div((a-block)*BigInt(j));
      if(i<terms)threshold=threshold.add(u);
    }
    const ceiling=t.mul(4).cmp(m+2+terms)<=0?threshold.add(u.mul(2)):null;
    return {order:m,terms,scale:t,threshold,ceiling,pairedCredit,conditional:true};
  }
  // ChenRule.trial. The true threshold is STRICTLY above every
  // finite partial sum, so equality with a partial sum suffices.
  function lateTest(m,level,terms,scale,drop) {
    const raw=prices(m,terms,scale);
    // PairedSelect.worksheet uses two inequalities on the same intervals.
    // Without the optional drop bound, only use the first score.
    const v=drop==null?null:read(drop,'Drop bound');
    if(v&&v.n===0n)throw Error('The drop is strictly positive on every sufficiently late interval. Use a positive upper bound or leave this field blank.');
    const saving=v==null?zero:raw.pairedCredit.sub(raw.scale.mul(v)).max(0);
    const result={...raw,drop:v,original:raw.threshold,paired:raw.threshold.add(raw.pairedCredit),
      switchAt:raw.pairedCredit.div(raw.scale),saving,threshold:raw.threshold.add(saving),
      ceiling:raw.ceiling?.add(saving)??null,method:saving.n>0n?'paired':'original'};
    if(level==null)return result;
    const neg=(typeof level==='string' && level.trim().startsWith('-')) || (Number.isSafeInteger(level)&&level<0);
    const deficit=read(neg?String(level).trim().slice(1):level,'Deficit').mul(neg?-1:1);
    const margin=result.threshold.sub(deficit);
    const status=margin.n>=0n?'sufficient':result.ceiling && deficit.cmp(result.ceiling)>=0?'outside':'refine';
    return {...result,deficit,margin,status,clears:status==='sufficient'};
  }
  // CrossSelect.linear_rule. The lowest odd order controls all
  // higher orders. At the lowest order only the smallest normalized
  // drop cap can help. No prime data or measured frequency enters.
  function scoreSweep(inputs,target='0',terms=10) {
    if(!Array.isArray(inputs)||!inputs.length||inputs.length>64)
      throw Error('Enter 1 to 64 score bounds.');
    const y=read(target,'Target');
    let first=null,cap=null;
    const parsed=inputs.map((s,i)=>{
      const line=i+1,fields=typeof s==='string'?s.trim().split(/\s+/):[];
      if(fields.length<3||fields.length>4||!/^[0-9]{1,3}$/.test(fields[0]))
        throw Error('Line '+line+' needs an odd order, scale, deficit and optionally a drop bound.');
      const [order,a,d,v]=fields;
      try{
        const r=lateTest(Number(order),d,terms,a,v);
        // ratio is the fraction of the leading term paid by the cap,
        // truncated at one. It equals quota / 0.34325 in CrossRule.
        const row={line,a,d,v,r,ratio:one.sub(r.saving.div(r.pairedCredit))};
        if(!first||r.order<first.r.order)first=cap=row;
        else if(r.order===first.r.order&&row.ratio.cmp(cap.ratio)<0)cap=row;
        return row;
      }catch(e){throw Error('Line '+line+'. '+e.message);}
    });
    const verdict=(lo,hi)=>lo.cmp(y)>=0?'sufficient':hi!=null&&hi.cmp(y)<=0?'outside':'refine';
    const rows=parsed.map(({line,a,d,v,r,ratio})=>{
      const higher=r.order>first.r.order;
      const help=higher?first:ratio.cmp(cap.ratio)>0?cap:null;
      const saving=higher?r.pairedCredit:r.pairedCredit.mul(one.sub(cap.ratio));
      const added=saving.sub(r.saving);
      let solo,soloUpper,lower,upper,status,alone;
      for(;;){
        solo=r.margin; soloUpper=r.ceiling?.sub(r.deficit)??null;
        lower=solo.add(added); upper=soloUpper?.add(added)??null;
        status=verdict(lower,upper); alone=verdict(solo,soloUpper);
        if(r.terms>=64||status!=='refine'&&alone!=='refine')break;
        r=lateTest(r.order,d,Math.min(64,r.terms+8),a,v);
      }
      return {line,order:r.order,scale:r.scale,deficit:r.deficit,drop:r.drop,terms:r.terms,
        partner:help?.line??null,method:higher?'lower-order':help?'transfer':r.method,
        solo,soloUpper,alone,added,saving,lower,upper,status};
    });
    const best=rows.reduce((a,b)=>a.lower.cmp(b.lower)<0?b:a);
    const upper=rows.every(t=>t.upper!=null)?rows.reduce((v,t)=>v.max(t.upper),best.upper):null;
    // A certified best pair may tie. If enclosures overlap we report
    // the proven lower bound without claiming to know the ranking.
    const winner=rows.every(t=>t===best||t.upper&&best.lower.cmp(t.upper)>=0||
      t.order===best.order&&t.scale.cmp(best.scale)===0&&
      best.saving.sub(best.deficit).cmp(t.saving.sub(t.deficit))>=0);
    const status=verdict(best.lower,upper),clears=status==='sufficient';
    return {rows,best:best.line,partner:best.partner,lower:best.lower,upper,winner,status,clears,
      target:y,needsPair:clears&&rows.every(t=>t.alone==='outside'),conditional:true,infinitudeProved:false};
  }
  // CompositeSheet. Both positive sums stop at the pair indexed by
  // n+1. The input bounds L * [F(a/L) - F(a/(2L))] / M.
  function compositeTest(input,scale='1/2',terms=11) {
    if(!Number.isSafeInteger(terms)||terms<1||terms>64)throw Error('Choose 1 to 64 terms.');
    const second=series(1,terms,scale),first=series(0,terms+1,scale);
    const a=first.scale,base=q('0.343248');
    const floor=first.threshold.add(second.threshold).add(second.pairedCredit).div(2);
    const threshold=floor.add(a.mul(base).div(2)),gain=two.div(a);
    const floorUpper=first.ceiling&&second.ceiling?
      first.ceiling.add(second.ceiling).add(second.pairedCredit).div(2):null;
    const ceiling=floorUpper?.add(a.mul(base).div(2))??null;
    const result={scale:a,terms,floor,floorUpper,threshold,ceiling,gain,
      coefficient:threshold.mul(gain),conditional:true};
    if(input==null)return result;
    const trial=read(input,'Composite score bound'), margin=threshold.sub(trial).mul(gain);
    const impossible=trial.cmp(floor)<=0;
    const status=impossible?'impossible':!floorUpper||trial.cmp(floorUpper)<0?'refine-floor':
      margin.n>=0n?'sufficient':ceiling&&trial.cmp(ceiling)>=0?'outside':'refine';
    return {...result,trial,margin:impossible||status==='refine-floor'?null:margin,status,clears:status==='sufficient'};
  }
  // MultiExact.best_single and MultiFeasible.viable. All upper
  // bounds must concern the same intervals. Compare with the lower
  // limit before using a row to infer a positive count.
  function compositeSweep(inputs,terms=11) {
    if(!Array.isArray(inputs)||!inputs.length||inputs.length>64)
      throw Error('Enter one to 64 lines, one scale and one upper bound per line.');
    const rows=inputs.map((line,i)=>{
      const pair=typeof line==='string'?line.trim().split(/\s+/):[];
      if(pair.length!==2)throw Error('Line '+(i+1)+' needs a scale and an upper bound.');
      const [a,d]=pair;
      try{
        let r=compositeTest(d,a,terms);
        while((r.status==='refine-floor'||r.status==='refine')&&r.terms<64)
          r=compositeTest(d,a,Math.min(64,r.terms+8));
        const upper=r.ceiling==null?null:r.ceiling.sub(r.trial).mul(r.gain);
        return {line:i+1,scale:r.scale,trial:r.trial,terms:r.terms,status:r.status,
          lower:r.margin,upper:r.margin==null?null:upper};
      }catch(e){throw Error('Line '+(i+1)+'. '+e.message);}
    });
    const result={rows,conditional:true,infinitudeProved:false};
    const bad=rows.filter(r=>r.status==='impossible');
    if(bad.length)return {...result,status:'impossible',lines:bad.map(r=>r.line),clears:false};
    if(rows.some(r=>r.status==='refine-floor'))return {...result,status:'refine-floor',clears:false};
    const best=rows.reduce((x,y)=>x.lower.cmp(y.lower)<0?y:x);
    const upper=rows.every(r=>r.upper!=null)?rows.reduce((v,r)=>v.max(r.upper),best.upper):null;
    const winner=rows.every(r=>r===best||r.upper&&best.lower.cmp(r.upper)>=0);
    const clears=best.lower.n>=0n;
    return {...result,best:best.line,winner,lower:best.lower,upper,clears,
      status:clears?'sufficient':upper&&upper.n<=0n?'outside':'refine'};
  }
  // SiftHull, SiftThreshold and SiftFeed. Missing caps are replaced
  // only by implications of supplied caps. A drop gives a STRICT
  // upper bound on the whole column, so the supremum can be open.
  function siftTest(full,halfGroup,live,drops,gain,terms=11) {
    const b=full==null?null:read(full,'Full group');
    const u=halfGroup==null?null:read(halfGroup,'Half group');
    const n=live==null?null:read(live,'Total charged group');
    const g=gain==null?zero:read(gain,'Lower bound on discounts');
    const threshold=q('0.343248'),base={full:b,half:u,live:n,discount:g,threshold,
      conditional:true,infinitudeProved:false};
    let budget=null;
    if(drops!=null){
      const c=compositeSweep(drops,terms);
      if(c.status==='impossible'||c.status==='refine-floor')
        return {...base,status:c.status,lines:c.lines,clears:false};
      // c.lower = q - min_i(2*d_i/a_i - K_i). The same line works
      // with every set of simultaneous group bounds.
      budget=threshold.sub(c.lower);
      Object.assign(base,{budget,line:c.best,terms:c.rows[c.best-1].terms});
      if(budget.cmp(g)<=0)return {...base,status:'impossible',reason:'discount',clears:false};
    }
    if(!budget&&!n&&(!b||!u))return {...base,clears:false,status:'incomplete'};
    const N=n??budget??b.add(u),B=b??N,U=u??N;
    const ordinary=N.min(B.add(U.div(2))).min(N.add(B).div(2));
    const direct=budget?.sub(g),mixed=budget?.add(B).div(2);
    const cap=budget?ordinary.min(direct).min(mixed):ordinary;
    const margin=threshold.sub(cap),active=[];
    if(budget&&cap.cmp(direct)===0)active.push(g.n?'discount':'drop');
    if(budget&&b&&cap.cmp(mixed)===0)active.push('mixed');
    const strict=active.length>0;
    if(n&&cap.cmp(n)===0)active.push('total');
    if(b&&u&&cap.cmp(B.add(U.div(2)))===0)active.push('groups');
    if(n&&b&&cap.cmp(N.add(B).div(2))===0)active.push('overlap');
    const lower=margin.max(0),clears=margin.n>0n||(strict&&margin.n===0n);
    // Reach the endpoint when it is closed. If the endpoint is open
    // and zero twins are still possible, realize exactly q in charges.
    const z=strict?threshold:cap,usedFull=z.min(B),usedHalf=z.sub(usedFull).mul(2);
    const witness=strict&&clears?null:{full:usedFull,half:usedHalf,
      excluded:g.sub(usedHalf.div(2)).max(0),twins:lower};
    return {...base,cap,strict,active,margin,lower,clears,status:clears?'sufficient':'outside',witness};
  }
  // The same signed decimal/fraction reader is used for both worksheets.
  function signed(x,name){
    if(x==null||x==='')return null;
    if(typeof x==='number'&&Number.isSafeInteger(x))return q(x);
    if(typeof x!=='string')throw Error('Enter '+name+' as a signed decimal or fraction.');
    const s=x.trim().replace(/^−/,'-');
    const value=read(s.replace(/^[+-]/,''),name);
    return s.startsWith('-')?value.mul(-1):value;
  }
  // Only k = 8, h = 7. ClumpRule.allowance is simultaneous in the inputs.
  // Entries are bounds for F_j/M. A question mark contributes no inequality.
  function twoTerms(y,z,direct) {
    const weight=q('0.445'),target=q('-1.23445'),alone=q('0.131521');
    const signal=direct??(y!=null&&z!=null?y.add(z.mul(weight)):null);
    const single=y!=null?y.sub(alone).div('1.22252'):null;
    const paired=signal==null?null:signal.sub(target).div('2.06845');
    return {weight,target,alone,signal,single,paired,
      coefficient:q('2.06845'),singleCoefficient:q('1.22252'),
      secondNeeded:z!=null?target.sub(z.mul(weight)).min(alone):alone,
      thirdNeeded:y!=null&&y.cmp(alone)<0?target.sub(y).div(weight):null,
      common:target.div(one.add(weight)),autoMax:q('-0.6191'),middleCap:q('1.3113')};
  }
  // LinearPlanner.plan and LinearParts.remaining. All components
  // refer to the same interval, screen, and Hardy–Littlewood unit M.
  // Each constant here is a certified lower endpoint.
  // ShapeMoment.collapse. The weights of triples of interval indices
  // reduce to seven exact binomial coefficients. No interval enumeration.
  const shapeCounts=(()=>{
    const values=[];
    let v=1n;
    for(let k=1;k<=9;k++){
      v=v*(1000005n-BigInt(k))/BigInt(k);
      if(k>=3)values.push(q(v));
    }
    return values;
  })();
  function shapeFactor(a) {
    const b=shapeCounts,t=a.div(1000000);
    function poly(x,y){
      const s=x.pow(2),u=y.pow(2);
      return b[0].add(b[1].mul(x).mul(3))
        .add(b[2].mul(s.add(y)).mul(3))
        .add(b[3].mul(s.mul(x).add(x.mul(y).mul(6))))
        .add(b[4].mul(s.mul(y).add(u)).mul(3))
        .add(b[5].mul(x).mul(u).mul(3)).add(b[6].mul(u).mul(y));
    }
    const lin=poly(t,zero),quad=poly(t.mul(2).add(t.pow(2)),t.pow(2).mul(2));
    const factor=one.sub(lin.sub(b[0]).pow(2).div(quad.sub(lin)).div(b[0]));
    if(factor.cmp('1/27')<0||factor.cmp(1)>=0)throw Error('Four-factor estimate out of range.');
    return factor;
  }

  // Shape.score and Slide.power_window hold for all sufficiently
  // large X. Only the screen and error are proved, never the input rate.
  function quarticTest(options={}) {
    const {quarticA,quarticPpm,quarticR,quarticC}=options;
    const moving=quarticR!==undefined||quarticC!==undefined;
    const absent=x=>x===undefined||x===null||x==='';
    const base={conditional:true,infinitudeProved:false,finiteInterval:false,
      hitFactors:[1,4],missFactors:[2,3]};
    const cost=q('0.11112');
    if(moving) {
      if(quarticA!==undefined||quarticPpm!==undefined)throw Error('Choose a fixed or a moving cutoff.');
      const r=read(quarticR===undefined?'1/4':quarticR,'Exponent r');
      if(r.n<=0n||r.cmp('1/3')>=0)throw Error('Use 0 < r < 1/3. The endpoints are excluded.');
      const coefficient=absent(quarticC)?null:read(quarticC,'Hit-rate coefficient c');
      const target=cost.div(two), limit=coefficient===null?null:coefficient.mul(two).sub(cost);
      return {...base,mode:'moving',r,coefficient,target,strict:true,
        ratePower:r.mul(2),payPower:r.mul(3),limit,
        status:limit===null?'target':limit.n>0n?'sufficient':'inconclusive'};
    }
    const a=read(quarticA===undefined?'0.01':quarticA,'Screen parameter a');
    if(a.n<=0n||a.cmp(1)>0)throw Error('Use 0 < a ≤ 1.');
    const ppm=absent(quarticPpm)?null:read(quarticPpm,'Hits per million survivors');
    if(ppm!==null&&ppm.cmp(1000000)>0)throw Error('The hit rate cannot exceed one million per million.');
    const k=a.add(4), y=a.div(k), y2=y.mul(y);
    let term=y,sum=zero;
    for(let j=0;j<5;j++){sum=sum.add(term.div(2*j+1));term=term.mul(y2);}
    const floor=a.mul('1.62186').max(sum.mul(8).sub(a.div(10000000)));
    const rawFour=cost.mul(a.pow(3)),factor=shapeFactor(a),four=rawFour.mul(factor);
    const previousPpm=rawFour.div(floor).mul(1000000);
    const target=four.div(floor),targetPpm=target.mul(1000000);
    const margin=ppm===null?null:ppm.div(1000000).mul(floor).sub(four);
    return {...base,mode:'fixed',a,k,cutoff:one.div(k),floor,four,ppm,target,targetPpm,
      rawFour,previousPpm,factor,reduction:one.sub(factor),
      strict:false,margin,status:margin===null?'target':margin.n>=0n?'sufficient':'inconclusive'};
  }

  function fixedTest(options={}) {
    const {fixedM:m=3,fixedTrial,fixedSignal,fixedParts:raw=''}=options;
    if(!Number.isSafeInteger(m)||m<2||m>512)throw Error('Choose 2 to 512 fixed sums.');
    const k=2*m+2,h=k-1,r=Math.max(0,Math.floor(6*k/25)-1);
    const anchor=m===2?q('2.77258872'):q('4.39444915').add(q('0.5614').mul(k-8));
    let price=null,band=null;
    if(r>=2){
      const beta=q('2.001'),len=q('0.694');
      let fact=1n;
      for(let i=2n;i<=r;i++)fact*=i;
      price=beta.mul(len.pow(r)).div(fact).div(one.sub(beta.pow(2).mul(len).div(r+1)));
      if(price.cmp(1)<0)band=q('0.5614').mul(k).mul(one.sub(price));
    }
    const floor=band?anchor.max(band):anchor,credit=floor.div(h);
    const threshold=credit.mul(-1),target=floor.div(-2);
    const direct=signed(fixedTrial,'the normalized score bound');
    if(typeof raw!=='string'||raw.length>4096) throw Error('Use up to 4,096 characters for the component bounds.');
    const tokens=raw.trim()?raw.trim().split(/\s+/):[];
    if(tokens.length>m)throw Error('There are only '+m+' cosine sums for this screen.');
    if(direct!==null&&tokens.length)throw Error('Choose either the combined score or separate lower bounds for this screen.');
    const input=signed(fixedSignal,'the weighted sum');
    if(input!==null&&m!==3)throw Error('The weighted sum uses m = 3 only.');
    if(input!==null&&(direct!==null||tokens.length))throw Error('Choose just one input mode.');
    const terms=tokens.map(token=>token==='?'?null:signed(token,'each cosine bound'));
    const known=terms.filter(t=>t!==null).length;
    const total=terms.reduce((a,t)=>t===null?a:a.add(t),zero);
    const missing=m-known,needed=target.sub(total);
    const score=direct??(missing?null:total.mul(2).div(h));
    const fullMargin=score?.add(credit)??null;
    const pair=m===3?twoTerms(terms[1],terms[2],input):null;
    let margin=fullMargin,route=margin?'full':null;
    for(const path of ['single','paired']){
      const test=pair?.[path];
      if(test&&(!margin||test.cmp(margin)>0)){route=path;margin=test;}
    }
    const useParts=direct===null&&input===null;
    // Compare thresholds only for the very same unknown quantity.
    let next=null;
    if(useParts&&missing&&(!margin||margin.n<0n)){
      next={route:'full',term:null,bound:needed};
      if(pair&&terms[1]!=null&&terms[2]==null&&pair.thirdNeeded!=null){
        if(missing===1&&needed.cmp(pair.thirdNeeded)<=0)next.term=3;
        else next={route:'paired',term:3,bound:pair.thirdNeeded};
      }else if(pair&&terms[1]==null){
        if(missing===1&&needed.cmp(pair.secondNeeded)<=0)next.term=2;
        else next={route:pair.secondNeeded.cmp(pair.alone)===0?'single':'paired',term:2,bound:pair.secondNeeded};
      }
    }
    return {m,k,h,r,anchor,price,band,floor,credit,threshold,target,score,fullMargin,pair,margin,route,next,
      method:floor.cmp(anchor)>0?'bands':'linear',
      missing:useParts?missing:null,known:useParts?known:null,
      needed:useParts&&missing?needed:null,
      perMissing:useParts&&missing?needed.div(missing):null,
      conditional:true,infinitudeProved:false,rangeApplicableToFiniteX:false,
      status:margin?.n>0n?'sufficient':margin?.n===0n?'positive':useParts&&missing?
        known?'partial':'missing':'inconclusive'};
  }
  // Rotate equal cosine readings by removing a smaller regular grid.
  // The rule is periodic in d = Omega - 1. Classify even enormous
  // multiplicities by divisibility, with no floating-point trigonometry.
  function turnPoint(m,step,factors) {
    if(!Number.isSafeInteger(m)||m<1||m>16383)throw Error('Choose 1 to 16,383 cosine sums.');
    if(!Number.isSafeInteger(step)||step<1||2*m%step)throw Error('The stride must divide twice the number of sums.');
    const f=read(factors,'Factor count').integer();
    if(f<=0n)throw Error('Count at least one prime factor.');
    const d=f-1n,period=2*m+step;
    if(d%BigInt(period)===0n)return one;
    return d%BigInt(step)===0n?q(-step).div(2*m):zero;
  }
  function turnTest(options={}) {
    const {turnM:m=6,turnK='1048576',turnBits:b=10,turnStep:step=2*m,
      turnFactors='25',turnTrial}=options;
    if(!Number.isSafeInteger(b)||b<0||b>4096)throw Error('Use a whole number from 0 to 4,096 for the accuracy.');
    const point=turnPoint(m,step,turnFactors);
    const k=read(turnK,'The screening parameter').integer();
    if(k<16n||k%8n)throw Error('The screening parameter must be a multiple of 8 starting at 16.');
    const width=k*k,need=(width-1n).toString(2).length+b;
    // ScreenTiltBound.fewest pertains to the power term, without the
    // separate 1 / log X. No particular finite interval is certified.
    const certify=Math.floor((3*need+2)/4),measure=Math.floor(3*need/2);
    const tolerance=one.div(two.pow(b)),trial=signed(turnTrial,'the proposed score in units of M');
    const all=[];
    const power=i=>q(width).div(two.pow(Math.floor((i+1)/3)));
    for(let j=1;j<=2*m;j++){
      if(2*m%j)continue;
      const period=2*m+j,penalty=q(j).div(2*m),over=power(period),under=power(j).mul(penalty);
      all.push({step:j,period,penalty,firstPenalty:j+1,firstReward:period+1,over,under,
        overAbsent:BigInt(period+1)>=k,underAbsent:BigInt(j+1)>=k});
    }
    const row=all.find(x=>x.step===step),margin=trial?.sub(tolerance)??null;
    return {m,k:String(k),b,step,point,factors:String(read(turnFactors,'Factor count')),row,all,need,certify,measure,
      tolerance,trial,margin,conditional:true,infinitudeProved:false,rangeApplicableToFiniteX:false,
      status:!margin?'missing':margin.n>0n?'sufficient':'inconclusive'};
  }
  // ScreenRule.worksheet. The exact limiting constant is exp(-gamma).
  // Use its Lean-verified lower endpoint, never a floating-point cutoff.
  function circleTest(trial){
    const input=signed(trial,'the proposed lower bound');
    const certified=q('0.5614'), margin=input?.add(certified)??null;
    return {input,threshold:certified.mul(-1),margin,conditional:true,infinitudeProved:false,
      status:!margin?'missing':margin.n<0n?'inconclusive':margin.n===0n?'positive':'sufficient'};
  }
  // ScreenRange.advance_iff, ScreenSharp.exact_range. Each state contains
  // all possible integers, including both endpoints. For fixed output x,
  // any integer y in [max(L,x,2x-u), min(H,2x-l)] is a predecessor.
  function advance(prev,b){
    if(!prev||b.lo.cmp(b.hi)>0)return null;
    const lo=zero.max(b.lo).max(prev.lo.add(b.lo).div(2).ceil());
    const hi=prev.hi.min(prev.hi.add(b.hi).div(2).floor());
    return lo.cmp(hi)>0?null:{lo,hi};
  }
  function screenTest(options={}){
    const {screenM:m=2,screenTotal,screenEta='0',screenError='0',screenRows='',screenBound}=options;
    const n=2*m+1;
    if(!Number.isSafeInteger(m)||m<1||!Number.isSafeInteger(n))throw Error('Use a positive integer m with 2m+1 in the exact integer range.');
    const clock=BigInt(n-1).toString(2).length;
    const test=circleTest(screenBound);
    const base={m,bins:n,stages:clock,test,infinitudeProved:false,conditional:true};
    if(screenTotal==null||screenTotal===''){
      if(screenRows)throw Error('Enter a survivor total for these rows.');
      return {...base,range:null,status:'missing'};
    }
    const P=read(screenTotal,'Survivor total'), eta=read(screenEta,'Total error'), delta=read(screenError,'Row error');
    const initial={lo:P.sub(eta).ceil().max(0),hi:P.add(eta).floor()};
    const radius=eta.cmp(delta)<=0?P.add(eta).div(2).min(eta.add(delta.mul(n-1)).div(n)):null;
    if(typeof screenRows!=='string'||screenRows.length>65536)throw Error('Enter signed readings as text, one per line.');
    const items=screenRows.trim()?screenRows.trim().split(/[\s,;]+/):[];
    if(items.length>clock)throw Error('There are only '+clock+' signed rows for '+n+' bins. Use ? to skip a row.');
    const unknown={lo:initial.hi.mul(-1),hi:initial.hi};
    const bands=Array.from({length:clock},(_,j)=>{
      const raw=items[j]??'?';
      if(raw==='?')return unknown;
      const args=raw.split(':');
      if(args.length>2||args.some(x=>!x))throw Error('Use a number, lower:upper or ? in row '+(j+1)+'.');
      const x=signed(args[0],'row '+(j+1)),y=args.length===2?signed(args[1],'row '+(j+1)):null;
      if(y&&x.cmp(y)>0)throw Error('Row '+(j+1)+' has its lower and upper bounds reversed.');
      return y?{lo:x.ceil(),hi:y.floor()}:{lo:x.sub(delta).ceil(),hi:x.add(delta).floor()};
    });
    const states=[initial.lo.cmp(initial.hi)<=0?initial:null];
    const rows=bands.map((band,j)=>{
      const next=advance(states[j],band);
      states.push(next);
      return {row:j+1,stride:2**j,band,missing:band===unknown,range:next};
    });
    const range=states.at(-1);
    const status=!range?'inconsistent':!range.hi.n?'zero':range.lo.n===0n?'undetermined':range.lo.cmp(range.hi)===0?'exact':'positive';
    const witness=x=>{
      let y=x;
      const losses=[];
      for(let j=clock-1;j>=0;j--){
        const z=states[j].lo.max(y).max(y.mul(2).sub(bands[j].hi));
        if(z.cmp(states[j].hi)>0||y.mul(2).sub(z).cmp(bands[j].lo)<0)throw Error('No predecessor for the requested count.');
        if(z.cmp(y)>0)losses.push({factors:1+2**j,count:z.sub(y)});
        y=z;
      }
      return {total:y,bins:[{factors:1,count:x},...losses.reverse()]};
    };
    // A row is essential for positivity if removing it brings zero back.
    const essential=[];
    if(range?.lo.n>0n)bands.forEach((b,j)=>{
      if(b!==unknown&&bands.reduce((s,v,i)=>advance(s,i===j?unknown:v),initial)?.lo.n===0n)essential.push(j+1);
    });
    return {...base,P,eta,delta,initial,rows,range,status,essential,
      conflict:range?null:states.indexOf(null),
      minimaxReal:radius,integerUniform:eta.n===0n&&P.d===1n&&P.n>0n?delta.cmp(1)<0:null,
      least:range?witness(range.lo):null,most:range?witness(range.hi):null};
  }
  // MirrorWorksheet. Both inputs may be signed. They can be centred at
  // any common baseline. Every strict comparison uses unreduced input
  // precision, even if the rounded display happens to show a tie.
  function divisorTest(funds,bill,target='0',j=0) {
    if(!Number.isSafeInteger(j)||j<0)throw Error('Choose a nonnegative integer for the log power.');
    const f=signed(funds,'the lower estimate'), c=signed(bill,'the charge ceiling');
    const y=read(target,'The requested count');
    const threshold=f?.sub(y)??null, requiredFunds=c?.add(y)??null;
    const margin=f&&c?f.sub(c):null,slack=margin?.sub(y)??null;
    return {funds:f,bill:c,target:y,logPower:j,threshold,requiredFunds,margin,slack,
      mixedThreshold:j===0?one.sub(y):null,strict:true,
      clears:slack!=null&&slack.n>0n,positive:margin!=null&&margin.n>0n,
      status:slack==null?'missing':slack.n>0n?'sufficient':slack.n===0n?'boundary':'short',
      infinitudeProved:false};
  }
  // The factor-count index is k+1 or k+2; the multiplier is for M L^k.
  function adjacent(k) {
    if(!Number.isSafeInteger(k)||k<0||k>maxOrder)throw Error('Use a factor index from 0 to '+maxOrder+'.');
    let coefficient=q('0.343248');
    for(let i=2;i<=k;i++)coefficient=coefficient.div(i);
    return {k,factors:[k+1,k+2],coefficient,thresholdKnown:false};
  }
  function solve(options={}) {
    const {X='1e12',order='auto',rate='paper',error='0',primeCap,sums}=options;
    const width=read(X,'X');
    if(width.d!==1n||width.cmp(16)<0)throw Error('X must be an integer at least 16.');
    const signOrder=least(width),env=envelope(width),stated=primeCap==null?env.population:read(primeCap,'Prime ceiling');
    const upper=env.population.min(stated);
    if(stated.d!==1n||stated.cmp(width)>0||stated.cmp(1)<0)throw Error('The prime ceiling must be a positive integer no larger than X.');
    const rateCap=rate==='paper'?env.high:read(rate,'Rate');
    const rateFloor=rate==='paper'?env.low:rateCap;
    if(rateCap.cmp(0)<=0||rateCap.cmp(half)>0)throw Error('Use a rate above 0 and at most 1/2.');
    const delta=read(error,'Absolute error'),plan=samplePlan(upper,rateFloor,rateCap,delta);
    const auto=plan.sufficient==null?signOrder:plan.sufficient-1;
    const m=order==='auto'?auto:order==='odd'?signOrder:order;
    if(!Number.isSafeInteger(m)||m<0||m>maxOrder)throw Error('Choose an order from 0 to '+maxOrder+'.');
    const k=amplification(m);
    const b=rateCap.pow(m+1).div(two.pow(triangle(m)));
    const margin=k.mul(delta), bias=b.mul(upper), centreShift=bias.div(2).mul(m%2?1:-1);
    const radius=margin.add(bias.div(2));
    const clearance=one.sub((m%2?upper.sub(1):upper).mul(b));
    // The asymptotic sieve comparison is for the last available odd
    // order only. Its sign need not agree with the centred estimate.
    const comparisonOrder=m%2?m:m===0?null:m-1;
    const comparison=comparisonOrder===null?null:costs(comparisonOrder);
    const result={m,sums:m+1,capacity:m%2?capacity(m):null,comparisonOrder,
      coefficient:comparison?.coefficient??null,floorCost:comparison?.floorCost??null,
      X:width,order:m,automatic:auto,signOrder,plan,rate:rate==='paper'?'paper':String(rateCap),
      rateCap,rateFloor,error:delta,amplification:k,uncertainty:margin,primeCap:upper,
      populationBits:env.k,primeCapAssumed:stated.cmp(env.population)<0,
      perMiss:b,worstLoss:bias,singleFloor:clearance,centreShift,radius,
      exactSign:m%2===1&&clearance.n>0n,uniqueIfConsistent:clearance.cmp(margin.mul(2))>0,
      nearestInteger:bias.add(margin).cmp(half)<0,centredRecovery:radius.cmp(half)<0,
      forecastApplicable:rate==='paper'&&comparisonOrder!==null,
      observations:null,infinitudeProved:false,
      screen:screenTest(options),
      rotated:turnTest(options),
      fixed:fixedTest(options),
      quartic:quarticTest(options),
      divisor:divisorTest(options.divisorFunds,options.divisorBill,options.divisorTarget,options.divisorPower),
      adjacent:adjacent(options.factorIndex??0),
      sift:siftTest(options.siftFull,options.siftHalf,options.siftTotal,options.siftDrops,options.siftGain,options.compositeTerms),
      scoreSweep:options.scoreBounds==null?null:scoreSweep(options.scoreBounds,options.scoreTarget,options.lateTerms),
      compositeSweep:options.compositeBounds==null?null:compositeSweep(options.compositeBounds,options.compositeTerms),
      composite:compositeTest(options.compositeDrop,options.compositeScale,options.compositeTerms),
      late:lateTest(options.lateOrder??1,options.deficit,options.lateTerms,options.lateScale,options.lateDrop)};
    if(sums==null)return result;
    if(!Array.isArray(sums)||sums.length!==m+1)throw Error('Supply exactly '+(m+1)+' sums in order, starting at F(r).');
    const samples=sums.map((v,i)=>read(v,'Sum '+(i+1)));
    let ceiling=upper;
    for(const x of samples) {
      if(x.sub(delta).cmp(ceiling)>0)throw Error('No decreasing sequence of true sums fits the given error and prime ceiling.');
      ceiling=ceiling.min(x.add(delta));
    }
    const steps=table(samples), estimate=steps[m][0];
    // A single uncertain sample can make a lower order preferable.
    // Intersect certified bounds from every contiguous set of samples.
    // See LiftEnvelope.section_error and LiftTables.{odd_cell,even_cell}.
    let lo=zero, hi=upper, lowerBy=null,upperBy=null;
    for(let j=0;j<=m;j++){
      const u=amplification(j).mul(delta);
      let price=rateCap.pow(j+1).div(two.pow(triangle(j)));
      const stride=two.pow(j+1);
      for(let i=0;i<steps[j].length;i++){
        const y=steps[j][i], loss=price.mul(upper);
        const lower=j%2?y.sub(u):y.sub(u).sub(loss).div(one.sub(price));
        const higher=j%2?y.add(u).add(loss).div(one.add(price)):y.add(u);
        if(lower.cmp(lo)>0){lo=lower;lowerBy={order:j,offset:i};}
        if(higher.cmp(hi)<0){hi=higher;upperBy={order:j,offset:i};}
        price=price.div(stride);
      }
    }
    const ordinaryLower=lo;
    let adaptive=null, adaptationChecks=0, incompatible=false;
    for(let j=1;j+2<=m;j+=2){
      const row=steps[j], uncertainty=amplification(j).mul(delta);
      for(let i=0;i+2<row.length;i++){
        const pair=choosePair(row[i],row[i+1],row[i+2],j+1,uncertainty);
        adaptationChecks++;
        if(pair.conflict){incompatible=true;continue;}
        if(pair.k!=null && (!adaptive || pair.bound.cmp(adaptive.bound)>0))
          adaptive={order:j,offset:i,k:pair.k,cancels:[pair.k+1,pair.k+2],bound:pair.bound};
        if(pair.bound.cmp(lo)>0){
          lo=pair.bound; lowerBy={order:j,offset:i,cancelFrom:pair.k===null?null:pair.k+1};
        }
      }
    }
    // ChenInterval.observed in every cell. Use the global lower bounds
    // inferred from all the readings, even the ones outside this cell.
    const oldLower=lo,oldUpper=hi,info=rangeCounts(samples,rateCap,delta);
    const required=q(info.from[1][info.end]);
    if(info.conflict || info.from[0][info.end]>upper.n)incompatible=true;
    if(upper.sub(required).cmp(hi)<0){
      hi=upper.sub(required);
      upperBy={required};
    }
    let applied=0;
    if(required.n && !incompatible)for(let j=0;j<=m;j++){
      const cost=info.from[1][j+1],terms=refundTerms(info,j);
      if(!cost && !terms.length)continue;
      const u=amplification(j).mul(delta),cap=upper.sub(cost);
      let price=rateCap.pow(j+1).div(two.pow(triangle(j))),a=rateFloor;
      const stride=two.pow(j+1);
      for(let i=0;i<steps[j].length;i++){
        const y=steps[j][i],loss=price.mul(cap),refund=refundAt(terms,j,a);
        const lower=j%2?y.sub(u).add(refund):y.sub(u).sub(loss).div(one.sub(price));
        const higher=j%2?y.add(u).add(loss).div(one.add(price)):y.add(u).sub(refund);
        if(lower.cmp(lo)>0){lo=lower;lowerBy={order:j,offset:i,refund,cancelled:q(cost)};}
        if(higher.cmp(hi)<0){hi=higher;upperBy={order:j,offset:i,refund,cancelled:q(cost)};}
        applied++;
        price=price.div(stride);
        a=a.div(two);
      }
    }
    const constraints={required,checks:info.checks,applied,throughFactors:info.end,
      beforeLower:oldLower,beforeUpper:oldUpper,
      lowerGain:lo.sub(oldLower),upperGain:oldUpper.sub(hi)};
    let minPairs=lo.ceil(),maxPairs=hi.floor(),varianceTightened=false;
    for(let i=0;i<m&&minPairs.cmp(maxPairs)<=0;i++){
      const [l,h]=varianceWindow(minPairs,maxPairs,samples[i].sub(delta),samples[i+1].add(delta),upper,rateCap.mul(2).div(two.pow(i)));
      varianceTightened ||= l.cmp(minPairs)>0 || h.cmp(maxPairs)<0;
      minPairs=l; maxPairs=h;
    }
    const centred=estimate.add(centreShift), rounded=centred.round();
    const conflict=incompatible||minPairs.cmp(maxPairs)>0||
      (result.centredRecovery&&(rounded.cmp(minPairs)<0||rounded.cmp(maxPairs)>0));
    result.observations={estimate,centred,rounded:conflict||!result.centredRecovery?null:rounded,ordinaryLower,adaptive,adaptationChecks,lowerBy,upperBy,constraints,varianceTightened,checks:triangle(m+1),firstColumn:steps.map(row=>row[0]),lower:lo,upper:hi,
      minPairs:conflict?null:minPairs,maxPairs:conflict?null:maxPairs,conflict,
      outcome:conflict?'incompatible':minPairs.n>0n?'positive':maxPairs.n===0n?'zero':'undetermined'};
    return result;
  }
  function bridge(model,m) {
    if(!model || model.status==='contradiction')return {state:'invalid'};
    const info=costs(m), input=model.minimum, cutoff=info.coefficient;
    return {state:input.cmp(cutoff)>0?'sufficient':input.n===0n?'zero':'short',
      input,cutoff,excess:input.sub(cutoff),conditional:true};
  }
  globalThis.TwinMoments={solve,costs,table,least,amplification,bridge,maxOrder,envelope,samplePlan,collision,varianceWindow,choosePair,rangeCounts,refundTerms,refundAt,lateTest,scoreSweep,compositeTest,compositeSweep,siftTest,divisorTest,screenTest,circleTest,quarticTest,fixedTest,turnTest,turnPoint,adjacent};
})();
