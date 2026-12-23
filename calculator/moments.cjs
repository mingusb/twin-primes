// Regression tests on polynomial coefficients and exact rational arithmetic.
// These tests do not sample prime intervals or validate distribution estimates.
'use strict';
const assert = require('node:assert/strict');
require('../docs/data.js');
require('../docs/engine.js');
require('../docs/moments.js');
const {q}=Twin, {costs,solve,bridge}=TwinMoments;
const eq=(x,y)=>assert.equal(q(x).cmp(y),0,String(x)+' differs from '+String(y));
const paper=solve({error:'1/20'});
assert.equal(paper.sums,7);
assert.equal(paper.plan.minimum,7);
assert.equal(paper.plan.necessary,7);
assert.equal(paper.plan.ambiguous,6);
eq(paper.plan.collisionCap,'10880317308');
assert(paper.radius.cmp('0.444')<0 && paper.centredRecovery);
assert(!paper.exactSign);
eq(paper.rateFloor,'1/8');
assert.equal(paper.comparisonOrder,5);
const collision=TwinMoments.collision(6,8);
assert.equal(String(collision.population),'10880317305');
const gap=solve({order:5,rate:'1/8',sums:collision.sums.map(String)});
assert(gap.plan.necessary===7 && gap.plan.witness==='exact');
assert.equal(gap.observations.outcome,'undetermined');
eq(gap.observations.minPairs,0);
const near=solve({X:16,rate:'1/16',primeCap:7,order:0,sums:['1']});
assert(near.primeCapAssumed&&near.centredRecovery);
eq(near.observations.rounded,1);
assert.equal(paper.observations,null);
assert.equal(paper.infinitudeProved,false);
assert(paper.nearestInteger);
eq(paper.rateCap,'1/6');
eq(paper.primeCap,'51282051282');
eq(solve({order:'odd'}).capacity,'36028797018963968');
eq(costs(1).singlePairCost,'64359/4000000');
eq(costs(1).floorCost,'8788456847210989/446461850419200000');
for(const [X,m] of [[16,3],[255,3],[256,3],[1024,3],[1025,5],['2097152',5],['2097153',7],['68719476736',7],['68719476737',9],['36028797018963969',11]]) {
  const plan=solve({X,error:'0.05',order:'odd'});
  assert(plan.nearestInteger && plan.uniqueIfConsistent && plan.exactSign);
  assert.equal(plan.order,m);
  eq(plan.primeCap,q(X).mul(2).div(BigInt(X).toString(2).length-1).floor());
  assert(costs(m-2).capacity.cmp(X)<0);
  assert(costs(m).capacity.cmp(X)>=0);
}
for(const [m,cut] of [[1,'.326'],[3,'2.0549e-4'],[5,'3.122e-9'],[7,'1.641e-15'],[9,'3.4e-23']]){
  const c=costs(m);
  assert(c.coefficient.cmp(cut)===(m===1?0:-1));
  assert.equal(bridge({minimum:c.coefficient},m).state,'short');
  assert.equal(bridge({minimum:c.coefficient.add('1e-45')},m).state,'sufficient');
  assert.equal(bridge({minimum:q(0)},m).state,'zero');
  assert.equal(bridge({status:'contradiction'},m).state,'invalid');
}
const poly=['6','2.75','1.6875','1.296875'];
const obs=solve({X:1024,rate:'1/2',order:3,sums:poly}).observations;
assert.deepEqual(obs.firstColumn.map(String),['6','-1/2','1','1']);
eq(obs.minPairs,1);eq(obs.maxPairs,1);
assert.equal(obs.checks,10);
const strict=solve({X:524288,order:3,rate:'1/2',sums:['2049','129','9','1.5']}).observations;
eq(strict.estimate,-31);eq(strict.ordinaryLower,0);eq(strict.minPairs,1);
assert.deepEqual(strict.adaptive.cancels,[5,6]);eq(strict.adaptive.bound,1);
assert.equal(strict.adaptationChecks,1);
const strictRounded=solve({X:524288,order:3,rate:'1/2',sums:['2049','129','9','1.5'],error:'0.05'}).observations;
eq(strictRounded.minPairs,1);
assert(!strictRounded.conflict);
// Independently expand one monomial with a power above, below or exactly
// at the first uncancelled degree. Every subtriangle must contain T.
for(const [m,j] of [[1,2],[3,1],[3,3],[3,4],[3,13],[5,6],[7,7],[9,10],[9,20]]){
  const samples=Array.from({length:m+1},(_,i)=>q(17).div(q(2).pow((i+1)*j)).add(3));
  const v=solve({X:1024,rate:'1/2',order:m,sums:samples.map(String)}).observations;
  let w=q('1/2').pow(j);
  for(let i=1;i<=m;i++)w=w.mul(q(2).pow(i).div(q(2).pow(j)).sub(1)).div(q(2).pow(i).sub(1));
  eq(v.estimate,q(3).add(w.mul(17)));
  assert(!v.conflict && v.minPairs.cmp(3)<=0 && v.maxPairs.cmp(3)>=0);
  if(j===m+1)eq(w.mul(-1),q(1).div(costs(m).capacity));
  const noisy=samples.map((u,i)=>String(u.add(i%2?'-1/40':'1/40')));
  const a=solve({X:1024,rate:'1/2',order:m,sums:noisy,error:'1/40'}).observations;
  assert(!a.conflict && a.minPairs.cmp(3)<=0 && a.maxPairs.cmp(3)>=0);
}
assert.equal(solve({X:100,order:1,sums:['5','0']}).observations.outcome,'incompatible');
assert.equal(solve({X:100,order:1,sums:['0','0']}).observations.outcome,'zero');
for(const bad of [{order:-1},{order:1.1},{order:129},{X:15},{X:'17.2'},{rate:'0'},{rate:'0.50000001'},
  {error:'-1'},{error:0.05},{primeCap:'1.1'},{X:'1e10000'},{sums:[]},{order:1,sums:['0','1']},{order:1,sums:[1,'x']}])
  assert.throws(()=>solve(bad));
// The three exact sums have precisely two possible answers under the
// 204-start ceiling. ChenExample.sharp_three proves both directions.
const demoOptions={X:1024,order:2,rate:'1/2',sums:['68','243/8','971/64']};
const demo=solve(demoOptions).observations;
eq(demo.constraints.beforeLower,0);eq(demo.constraints.lowerGain,'20/21');
eq(demo.lowerBy.cancelled,112);eq(demo.minPairs,1);eq(demo.maxPairs,2);
for(const row of [[1,112,0,88],[2,98,56,24]])for(let i=0;i<3;i++)
  eq(row.reduceRight((x,v)=>x.div(2**(i+1)).add(v),q(0)),demoOptions.sums[i]);
const {lateTest,adjacent,rangeCounts,refundAt,refundTerms}=TwinMoments;
eq(adjacent(0).coefficient,'0.343248');eq(adjacent(3).coefficient,'7151/125000');
eq(lateTest(1,undefined,1).threshold,'4119/256000');
eq(lateTest(1,'-1/32',1).margin,'12119/256000');
assert(lateTest(1,'0.01608975').clears && lateTest(1,'0.019684675944').clears);
assert(lateTest(1,'0.019684675945').status==='outside');
assert(lateTest(1,'0.019684675944',5).status==='refine');
assert(lateTest(1,'4119/256000',1).clears);
assert(lateTest(1,'0.0161',1).status==='refine');
assert.equal(lateTest(1,'1',1,'4').ceiling,null);
assert(lateTest(1,'-1').clears && lateTest(1,-1).clears);
// SiftHull and SiftData. Check the field omissions, the optimizer,
// and strictness at equality independently of the moment calculation.
const {siftTest}=TwinMoments;
const sf=siftTest('0.2',null,'0.44');
eq(sf.cap,'0.32');eq(sf.lower,'0.023248');
assert.deepEqual(sf.active,['overlap']);
assert(!sf.infinitudeProved && sf.clears);
assert.equal(siftTest('0.2').status,'incomplete');
assert.equal(siftTest(null,'0.1').status,'incomplete');
assert.equal(siftTest(null,null,'0.343248').status,'outside');
assert(siftTest(null,null,'0.343247999999999999999').clears);
assert.equal(siftTest('0.2','0.286496').clears,false);
assert.equal(siftTest('0.2','0.40').clears,false);
assert.equal(siftTest('0.2','0.20').clears,true);
assert.throws(()=>siftTest('-1','0.1'));
assert.deepEqual(solve({...demoOptions,siftFull:'0.2',siftTotal:'0.44'}).observations,demo);
for(const b of [null,'0','0.4','3/20'])for(const u of [null,'7/10','0','0.2'])for(const n of [null,'0','0.9','0.3']){
  const v=siftTest(b,u,n);
  if(n==null&&(u==null||b==null)){assert.equal(v.status,'incomplete');continue;}
  const w=v.witness;
  if(b!=null)assert(w.full.cmp(b)<=0);
  if(u!=null)assert(w.half.cmp(u)<=0);
  if(n!=null)assert(w.full.add(w.half).cmp(n)<=0);
  eq(w.full.add(w.half.div(2)),v.cap);
  assert(w.twins.add(v.cap).cmp(v.threshold)>=0 && w.twins.n>=0n);
  assert.equal(v.clears,w.twins.n>0n);
  assert(v.active.length>0);
}
// The strict bound from SiftWorksheet can make a difference even
// when neither input by itself forces a positive answer.
const mixedSift=siftTest('0.2',null,null,['1/2 0.20']);
assert(mixedSift.strict && mixedSift.clears && mixedSift.active[0]==='mixed');
assert(mixedSift.margin.cmp('0.0171757140287')>0 && mixedSift.margin.cmp('0.0171757140288')<0);
assert(!siftTest(null,null,null,['1/2 0.20']).clears);
assert(siftTest(null,null,null,['1/2 0.20'],'0.11').clears);
assert.equal(siftTest(null,null,null,['1/2 0.20'],'0.46').status,'impossible');
assert.equal(siftTest('0.2',null,null,['1/2 0.06']).status,'impossible');
assert(siftTest(null,null,'0.343248',['1/2 0.20']).strict===false);
const flat=siftTest(null,null,null,['1/2 0.20']);
const eqFull=q('0.343248').mul(2).sub(flat.budget);
const tie=siftTest(String(eqFull),null,null,['1/2 0.20']);
assert(tie.strict && tie.clears && tie.margin.n===0n && !tie.witness);
const several=siftTest('0.2',null,null,['1 0.81','1/2 0.20','1/4 0.14']);
eq(several.margin,mixedSift.margin);assert.equal(several.line,2);
const {compositeTest}=TwinMoments;
for(const a of ['1/8','1/2','1','4'])for(const n of [1,4,11,22]){
  const u=compositeTest(null,a,n);
  let series=q('0.343248'),f=1n;
  for(let k=1;k<=n+1;k++){
    f*=BigInt(k);
    series=series.add(q(2).sub(q(1).div(1n<<BigInt(k))).mul(q(a).pow(k)).mul('0.34325').div(f));
  }
  eq(u.coefficient,series);
  eq(u.threshold.sub(u.floor),q(a).mul('0.171624'));
  if(u.ceiling)assert(u.ceiling.cmp(compositeTest(null,a,n+7).threshold)>0);
}
assert.equal(compositeTest('0.08696385701425').status,'impossible');
assert.equal(compositeTest('0').margin,null);
assert(compositeTest('0.17277585701425').clears);
assert.equal(compositeTest('0.172775857015').status,'outside');
assert.equal(compositeTest('0.12').margin.str(12,'down'),'0.211103428057');
assert.equal(compositeTest('0.12', '4', 1).status,'impossible');
assert.throws(()=>compositeTest('-0.1'));
assert.deepEqual(solve({...demoOptions,compositeDrop:'0.12'}).observations,demo);
const {compositeSweep}=TwinMoments;
const batch=['1/4 0.05','1/2 0.12','1 0.50'];
const ranking=compositeSweep(batch);
assert.equal(ranking.status,'sufficient');
assert.equal(ranking.best,3);
assert(ranking.winner&&ranking.lower.cmp('0.300174')>0&&ranking.upper.cmp('0.300175')<0);
assert.equal(compositeSweep([...batch].reverse()).best,1);
assert.equal(compositeSweep([...batch,'1/2 0.078']).status,'impossible');
assert.equal(compositeSweep(['1/8 0.03','1/4 0.063']).status,'outside');
assert.equal(compositeSweep(['1 0.5','1 0.5']).winner,false);
assert.throws(()=>compositeSweep(['1/2 0.04','1']),/Line 2/);
assert.throws(()=>compositeSweep(['0 1']),/positive scale/);
assert.throws(()=>compositeSweep([]));
assert.throws(()=>compositeSweep(Array(65).fill('1 0.5')));
assert.deepEqual(solve({...demoOptions,compositeBounds:batch}).observations,demo);
// CrossDigits proves both sides of each interval without using any prime samples.
const {scoreSweep}=TwinMoments;
const mixedScales=['1 1/2 0.03 0.10','1 1/4 0.01 0.02'];
const mixedOrders=['1 1/2 0.03','3 1/2 0.00003'];
for(const [lines,best,lo,hi] of [[mixedScales,1,'0.012590925944','0.012590925945'],
    [mixedOrders,2,'0.000040824124','0.000040824125']]){
  const r=scoreSweep(lines,lo);
  assert(r.needsPair&&r.clears&&r.winner&&!r.infinitudeProved);
  assert.equal(r.best,best);
  assert.equal(r.partner,3-best);
  assert.equal(scoreSweep(lines,hi).status,'outside');
  for(const l of lines)assert.equal(scoreSweep([l]).status,'outside');
  eq(scoreSweep([...lines].reverse(),lo).lower,r.lower);
}
eq(scoreSweep(mixedScales).rows[0].added,'0.02290625');
eq(scoreSweep(mixedOrders).rows[1].added,'1373/24576000');
assert.equal(scoreSweep(['1 1/2 0.03 0.04']).partner,null);
assert(scoreSweep(['3 1 -1','3 1 -1']).winner);
assert(scoreSweep(['1 1/2 4119/256000'],'0',1).clears);
assert.throws(()=>scoreSweep(['1 1/4 0 0']),/strictly positive/);
assert.throws(()=>scoreSweep(['1 1/2 0','2 1/2 0']),/Line 2/);
assert.throws(()=>scoreSweep(['1 1/2']),/Line 1/);
assert.throws(()=>scoreSweep([],0));
assert.throws(()=>scoreSweep(mixedScales,'-0.01'));
assert.deepEqual(solve({...demoOptions,scoreBounds:mixedOrders}).observations,demo);
// Compare the linear selection rule with every ordered pair on a mixed worksheet.
const checkLines=['5 1/4 0.001 1/10','1 1/4 0.01 0.02','1 1/2 0.03 0.10','3 2 0.03',
  '1 2 0.3 2/9','7 4 0.003 1e-22','1 1/8 0.04','3 1 0.006 1/9'];
for(let top=1;top<=checkLines.length;top++){
  const all=scoreSweep(checkLines.slice(0,top));
  for(const u of all.rows){
    const credit=lateTest(u.order,null,u.terms,String(u.scale)).pairedCredit;
    let gain=q(0);
    for(const t of all.rows){
      if(t.order<u.order)gain=credit;
      if(t.order===u.order&&t.drop)
        gain=gain.max(credit.sub(t.drop.mul(u.scale).mul(u.scale.div(t.scale).pow(u.order))));
    }
    eq(u.saving,gain);
  }
}
const both=lateTest(1,'0.03',10,'1/2','0.04');
eq(both.pairedCredit,'0.04290625');
eq(both.switchAt,'0.0858125');
eq(both.saving,'0.02290625');
assert(both.clears&&both.method==='paired'&&!lateTest(1,'0.03').clears);
eq(both.threshold,both.original.add(both.saving));
eq(both.paired,both.original.add('0.04290625'));
for(const v of ['0.0858125','0.09','1']){
  const mix=lateTest(1,'0.03',10,'1/2',v);
  eq(mix.threshold,both.original);eq(mix.saving,0);
  assert.equal(mix.method,'original');
}
assert.throws(()=>lateTest(1,'0.03',10,'1/2','-0.04'));
assert(lateTest(1,'0.042590925944',10,'1/2','0.04').clears);
assert.equal(lateTest(1,'0.042590925945',10,'1/2','0.04').status,'outside');
assert.deepEqual(solve({...demoOptions,deficit:'0.03',lateDrop:'0.04'}).observations,demo);
for(const m of [1,3,7,13])for(const a of ['1/4','1/2','1','2']){
  // Check PairedSelect.adjust directly on a positive polynomial.
  const rates=Array.from({length:m+1},(_,i)=>q(a).div(2**i));
  const readings=rates.map(t=>t.pow(m+3).add(t.mul(5)).add(3));
  const h=TwinMoments.table(readings);
  const drop=h[m-1][0].sub(h[m-1][1]).div(2**m-1);
  const paired=TwinMoments.table(readings.map((v,i)=>v.mul(rates[i].add(1))));
  eq(paired[m][0],h[m][0].sub(drop.mul(a)));
  const trial=lateTest(m,null,5,a);
  eq(trial.pairedCredit,trial.switchAt.mul(a));
  assert.throws(()=>lateTest(m,null,5,a,'0'),/strictly positive/);
  const half=lateTest(m,null,5,a,trial.switchAt.div(2).toString());
  eq(half.saving,trial.pairedCredit.div(2));
  eq(half.threshold.add(half.saving),trial.paired);
  let partial=q(0),factorial=1n;
  for(let j=1;j<=m+6;j++){
    factorial*=BigInt(j);
    if(j<=m)continue;
    const coeff=Array.from({length:m+1},(_,i)=>q(a).div(2**i).pow(j+1));
    const w=TwinMoments.table(coeff).at(-1)[0].mul(-1);
    partial=partial.add(w.mul('0.34325').div(factorial));
    const r=lateTest(m,null,j-m,a);
    eq(partial,r.threshold);
    if(r.ceiling)assert(r.ceiling.cmp(lateTest(m,null,j-m+10,a).threshold)>0);
  }
}
assert.deepEqual(solve({...demoOptions,deficit:'0.014'}).observations,demo);
for(const bad of [{lateOrder:2},{deficit:'x'},{factorIndex:-1},{lateTerms:0},{lateTerms:65},{lateScale:0},{lateScale:'1e60'}])assert.throws(()=>solve(bad));
// Check the integer DP and every weight against direct products. No
// prime list, interval sampling or assumptions about the distribution.
for(const row of [[0,0,0,5,8,90,37,290,600],[2,98,56,24],[5,0,60,28,2,0,0,17]]){
  const width=7,err=q('1/8192');
  const noisy=Array.from({length:width},(_,i)=>row.reduceRight((x,c)=>x.div(2**(i+1)).add(c),q(0)).add(err.mul(i%2?1:-1)).max(0));
  const info=rangeCounts(noisy,q('1/2'),err);
  assert(!info.conflict);
  for(let i=0;i<info.end;i++)for(let j=i+1;j<=info.end;j++){
    const count=BigInt(row.slice(i,j).reduce((a,b)=>a+b,0));
    assert(info.bounds[i][j]<=count && info.from[i][j]<=count);
    for(let start=0;start<=i;start++)assert(info.from[start][j]-info.from[start][i]>=info.bounds[i][j]);
  }
  for(let j=0;j<width;j++){
    const C=info.from[j+1];
    let sum=q(0);
    for(let a=j+1;a<info.end;a++){
      let w=q('1/4').pow(a);
      for(let i=1;i<=j;i++)w=w.mul(q(1).sub(q(2).pow(i).div(q(2).pow(a)))).div(q(2).pow(i).sub(1));
      sum=sum.add(w.mul(C[a+1]-C[a]));
    }
    eq(refundAt(refundTerms(info,j),j,q('1/4')),sum);
  }
  const p=solve({X:'1e6',order:width-1,rate:'1/2',error:String(err),sums:noisy.map(String)}).observations;
  assert(!p.conflict && p.maxPairs.cmp(row[0])>=0 && p.minPairs.cmp(row[0])<=0);
}
const divRule=TwinMoments.divisorTest;
const few=divRule('1','.99','.0099');
assert(few.clears&&few.positive&&few.status==='sufficient'&&!few.infinitudeProved);
eq(few.threshold,'0.9901');eq(few.slack,'1/10000');eq(few.margin,'1/100');
eq(few.mixedThreshold,'9901/10000');
assert.equal(divRule('1','99/100','1/100').status,'boundary');
assert.equal(divRule('1','1').status,'boundary');
assert.equal(divRule('-21/10','−2.1001','0.00009',8).status,'sufficient');
assert.equal(divRule('0','-1/7','1/8',1).mixedThreshold,null);
assert.equal(divRule('0','1e-50').status,'short');
assert.equal(divRule('1','0.99010000000000000000001','99/10000').status,'short');
assert(divRule('1','0.99009999999999999999999','99/10000').clears);
eq(divRule('', '-2','0.5').requiredFunds,'-3/2');
assert.equal(divRule().status,'missing');
assert.equal(divRule('0',null).threshold.n,0n);
assert.throws(()=>divRule('1','2','-0.1'));
assert.throws(()=>divRule('1','','0',-1));
assert.throws(()=>divRule('1','','0',.5));
assert.throws(()=>divRule('','-1/0'));
assert.throws(()=>divRule('++3','1'));
assert.throws(()=>divRule('1','<b>'));
for(let i=-12;i<=12;i++)for(let k=-12;k<=12;k++){
  const m=divRule(String(i)+'/7',String(k)+'/7','5/7',1000);
  assert.equal(m.clears,i-k>5);assert.equal(m.positive,i>k);
  assert.equal(m.status==='boundary',i-k===5);
  const n=divRule(String(i+233)+'/7',String(k+233)+'/7','5/7',2);
  assert.equal(m.margin.cmp(n.margin),0);
}
console.log('All-factor rule, signed charges, paper constants, cell bounds, rounding, contradictions and strict comparisons passed.');

// Signed rows and the circle theorem. These are exact algebraic checks on
// constructed histograms only. They use no table of primes.
{
  const {screenTest:signs,circleTest}=TwinMoments;
  const ex={screenTotal:'14',screenRows:'-2 0 -1'};
  const r=signs(ex);
  assert.deepEqual(r.essential,[1,2,3]);assert.equal(r.status,'exact');
  assert.deepEqual(r.rows.map(v=>String(v.range.lo)),['6','3','1']);
  assert.equal(String(r.range.hi),'1');
  for(const s of ['? 0 -1','-2 ? -1','-2 0 ?'])eq(signs({...ex,screenRows:s}).range.lo,0);
  eq(signs({...ex,screenRows:'-2 ? -1'}).range.hi,2);
  const exact=signs({...ex,screenError:'99999999999999999/100000000000000000'});
  assert(exact.integerUniform);assert.equal(exact.status,'exact');
  assert.equal(signs({...ex,screenRows:'-1 0 -1'}).conflict,1);
  assert.equal(signs({...ex,screenTotal:'0.5'}).conflict,0);
  assert.equal(signs({...ex,screenRows:'-2 0.2 -1'}).conflict,2);
  assert.throws(()=>signs({...ex,screenRows:'-2 0::1 -1'}));
  assert.throws(()=>signs({...ex,screenRows:'-2 3:1 -1'}));
  assert.throws(()=>signs({...ex,screenRows:'-2 0 1 -1'}));
  const sharp=signs({...ex,screenError:'1'});
  eq(sharp.minimaxReal,'4/5');assert(!sharp.integerUniform);
  eq(signs({screenTotal:'0.1',screenError:'1'}).minimaxReal,'1/20');
  eq(signs({...ex,screenError:'3/2',screenEta:'1/2'}).minimaxReal,'13/10');
  assert.equal(signs({...ex,screenEta:'1'}).minimaxReal,null);
  for(const v of [sharp,signs({...ex,screenEta:'1/2',screenRows:'-2:3 ? -1.1:0'}),
       signs({screenM:512,screenTotal:'1e70',screenError:'7',screenRows:'? -5 1:4'})]){
    for(const [w,edge] of [[v.least,v.range.lo],[v.most,v.range.hi]]){
      eq(w.bins[0].count,edge);
      const at=h=>w.bins.filter(b=>(b.factors-1)%h===0).reduce((s,b)=>s.add(b.count),q(0));
      eq(at(1),w.total);
      assert(w.total.cmp(v.initial.lo)>=0&&w.total.cmp(v.initial.hi)<=0);
      for(const row of v.rows){
        const b=at(2*row.stride).mul(2).sub(at(row.stride));
        assert(b.cmp(row.band.lo)>=0&&b.cmp(row.band.hi)<=0);
      }
    }
  }
  assert.equal(circleTest('-0.561400000000000001').status,'inconclusive');
  assert.equal(circleTest('−0.5614').status,'positive');
  eq(circleTest('-0.56').margin,'7/5000');
  assert(!circleTest('-0.56').infinitudeProved);
}
console.log('Sharp integer ranges, endpoint witnesses, real error bounds and screened threshold passed.');
{
  const {quarticTest}=TwinMoments;
  const fixed=quarticTest();
  assert.equal(fixed.status,'target');assert.equal(fixed.margin,null);
  eq(fixed.cutoff,'100/401');eq(fixed.rawFour,'0.00000011112');
  assert(fixed.previousPpm.cmp('5.56987')>0&&fixed.previousPpm.cmp('5.56988')<0);
  assert(fixed.targetPpm.cmp('5.52835')>0&&fixed.targetPpm.cmp('5.52836')<0);
  assert(fixed.four.cmp('0.000000110292')<0);
  assert(fixed.factor.cmp('0.9925447')>0&&fixed.factor.cmp('0.9925448')<0);
  assert.equal(quarticTest({quarticPpm:'5.53'}).status,'sufficient');
  assert.equal(quarticTest({quarticPpm:'5.52835'}).status,'inconclusive');
  const broad=quarticTest({quarticA:1,quarticPpm:40000});
  assert(broad.target.cmp('0.0371942')>0&&broad.target.cmp('0.0371943')<0);
  assert(broad.factor.cmp('0.5428708')>0&&broad.factor.cmp('0.5428709')<0);
  assert(broad.previousPpm.cmp('68510')>0&&broad.previousPpm.cmp('68520')<0);
  assert(broad.four.cmp('0.060324')<0&&broad.margin.cmp('0.00455')>0);
  assert(broad.ppm.cmp(broad.previousPpm)<0&&broad.status==='sufficient');
  assert.equal(quarticTest({quarticA:1,quarticPpm:37194}).status,'inconclusive');
  // Both papers report the same two sufficient rates, rounded upward.
  for(const file of ['paper/main.tex','research/gap-two/Scoring.tex']){
    const tex=require('node:fs').readFileSync(require('node:path').join(__dirname,'..',file),'utf8');
    for(const digits of [broad.previousPpm.div(10000).str(3,'up'),broad.targetPpm.div(10000).str(5,'up'),
       fixed.previousPpm.str(5,'up'),fixed.targetPpm.str(5,'up')]){
      assert(tex.includes(digits),file+' is missing the calculator rate '+digits);
    }
  }
  assert.equal(quarticTest({quarticPpm:'5'}).status,'inconclusive');
  assert.equal(quarticTest({quarticPpm:'6'}).status,'sufficient');
  assert(quarticTest({quarticPpm:6}).margin.cmp('0.000000009409')>0);
  // Independent computation of P(x,y) directly from the coefficient formula.
  const choose=(n,k)=>{
    let num=1n,den=1n;
    for(let i=0n;i<k;i++){num*=n-i;den*=i+1n;}
    assert.equal(num%den,0n); return q(num/den);
  };
  const coeff=Array.from({length:7},(_,i)=>choose(1000004n,BigInt(3+i)));
  eq(coeff[0],166668166671000004n);
  const poly=(x,y)=>{
    let total=q(0);
    const z=[q(1),x,y];
    for(let i=0;i<3;i++)for(let j=0;j<3;j++)for(let k=0;k<3;k++)
      total=total.add(coeff[i+j+k].mul(z[i]).mul(z[j]).mul(z[k]));
    return total;
  };
  for(const a of ['1','0.01','1/3','1/8192','3/5789','1e-12']){
    const x=quarticTest({quarticA:a});
    assert(x.floor.cmp(q(a).mul('1.62186'))>=0);
    assert(x.floor.cmp(q(a).mul(2))<0);
    const t=q(a).div(1000000);
    const s=poly(t,q(0)),d=poly(t.mul(2).add(t.pow(2)),t.pow(2).mul(2));
    eq(x.reduction,s.sub(coeff[0]).pow(2).div(d.sub(s)).div(coeff[0]));
    eq(x.factor.add(x.reduction),1);
    eq(x.four,x.rawFour.mul(x.factor));
    assert(x.factor.cmp(1)<0&&x.factor.cmp('1/27')>=0);
    assert(x.previousPpm.cmp(x.targetPpm)>0);
    eq(x.target.mul(x.floor),x.four);
    const edge=quarticTest({quarticA:a,quarticPpm:String(x.targetPpm)});
    assert.equal(edge.status,'sufficient');eq(edge.margin,0);
    assert.equal(quarticTest({quarticA:a,quarticPpm:String(x.targetPpm.mul('0.99999999999999'))}).status,'inconclusive');
    assert.equal(edge.infinitudeProved,false);assert.equal(edge.finiteInterval,false);
  }
  assert.equal(quarticTest({quarticR:'1/4'}).status,'target');
  const limit=quarticTest({quarticC:'0.05556'});
  assert.equal(limit.status,'inconclusive');eq(limit.limit,0);
  const moving=quarticTest({quarticC:'0.0556'});
  assert(moving.strict);assert.equal(moving.status,'sufficient');
  eq(moving.limit,'0.00008');eq(moving.ratePower,'1/2');eq(moving.payPower,'3/4');
  assert.equal(solve({quarticR:'1/5',quarticC:'0.0555600000001'}).quartic.status,'sufficient');
  assert.equal(solve({quarticR:'1/5',quarticC:'0.0555599999999'}).quartic.status,'inconclusive');
  for(const opts of [{quarticA:'0'},{quarticA:'1.01'},{quarticPpm:'1000001'},{quarticPpm:'-1'},
      {quarticR:'1/3'},{quarticR:'0'},{quarticC:'-1'},{quarticPpm:'4',quarticR:'0.05'},
      {quarticA:'0.5',quarticC:'0.02'},{quarticA:'NaN'}])assert.throws(()=>quarticTest(opts));
}
console.log('Fixed and moving four-factor bounds passed.');
{
  const {fixedTest}=TwinMoments;
  const full=fixedTest({fixedTrial:'-0.62'});
  eq(full.margin,'0.00777845');
  assert.equal(full.h,7);assert.equal(full.k,8);
  assert.equal(fixedTest({fixedTrial:'-0.62777845000001'}).status,'inconclusive');
  assert.equal(fixedTest({fixedTrial:'−0.62777845'}).status,'positive');
  assert.equal(fixedTest({fixedParts:'-0.73 -0.73 ?'}).status,'partial');
  eq(fixedTest({fixedParts:'-0.73 -0.73 ?'}).needed,'-0.737224575');
  eq(fixedTest({fixedParts:'? -73/100'}).perMissing,'-0.7336122875');
  eq(fixedTest({fixedParts:'-0.73 -0.73 -0.737224575'}).fullMargin,'0');
  const tight=fixedTest({fixedParts:'? -.73 -.73'});
  assert.equal(tight.route,'paired');
  assert.equal(tight.status,'sufficient');
  eq(tight.margin,'3592/41369');
  assert.equal(tight.missing,1);
  assert.equal(tight.score,null);
  assert.equal(tight.next,null);
  eq(tight.pair.common,'-24689/28900');
  const gap=fixedTest({fixedParts:'-0.73 -0.73 ?'}).next;
  assert.equal(gap.term,3);
  assert.equal(gap.route,'paired');
  eq(gap.bound,'-10089/8900');
  assert.equal(fixedTest({fixedParts:'? -0.73 -10089/8900'}).status,'positive');
  assert.equal(fixedTest({fixedParts:'? -0.73 -1.1336'}).status,'partial');
  assert.equal(fixedTest({fixedParts:'? ? -0.73'}).next.term,2);
  eq(fixedTest({fixedParts:'? ? -0.73'}).next.bound,'-0.9096');
  assert.equal(fixedTest({fixedParts:'? .131521 ?'}).status,'positive');
  assert.equal(fixedTest({fixedParts:'? .1315209 ?'}).status,'partial');
  assert.equal(fixedTest({fixedParts:'0 0 0'}).route,'full');
  assert.equal(fixedTest({fixedParts:'? -0.854 -0.854'}).margin.cmp('0.000203'),1);
  assert.equal(fixedTest({fixedParts:'? -0.855 -0.855'}).status,'partial');
  assert.equal(fixedTest({fixedSignal:'-1.23445'}).status,'positive');
  assert.equal(fixedTest({fixedSignal:'-1.2344500001'}).status,'inconclusive');
  assert.equal(fixedTest({fixedM:4,fixedParts:'? -0.73 -0.73'}).pair,null);
  for(const opts of [{fixedM:4,fixedSignal:'0'},{fixedTrial:'0',fixedSignal:'0'},
    {fixedSignal:'1',fixedParts:'?'},{fixedSignal:'bad'}])assert.throws(()=>fixedTest(opts));
  assert.equal(fixedTest({fixedParts:'-0.73 -0.73 -0.737224576'}).fullMargin.cmp(0),-1);
  assert.equal(fixedTest({fixedParts:'-0.73 -0.73 -0.73'}).margin.cmp('0.002'),1);
  assert.equal(fixedTest({fixedM:12}).r,5);
  assert.equal(fixedTest({fixedM:12}).method,'bands');
  assert(fixedTest({fixedM:12}).price.cmp('0.005001')<0);
  eq(fixedTest({fixedM:2}).credit,'0.554517744');
  assert.equal(fixedTest({fixedM:512}).r,245);
  for(const m of [2,3,4,5,7,9,10,11,12,13,30,50,64,128,512]){
    const r=fixedTest({fixedM:m});
    assert(r.credit.cmp(full.credit)===(m===3?0:-1));
    assert(!r.rangeApplicableToFiniteX&&!r.infinitudeProved);
    assert.equal(r.status,'missing');
    eq(r.perMissing.mul(m),r.target);
    if(r.r>=2)assert(25*(r.r+1)<=6*r.k&&25*(r.r+2)>6*r.k);
  }
  for(const opts of [{fixedTrial:'0',fixedParts:'0'},{fixedParts:'0 0 0 0'},{fixedParts:'x'},
     {fixedM:1},{fixedM:3.5},{fixedM:513},{fixedParts:'??'},{fixedTrial:'--3'}])assert.throws(()=>fixedTest(opts));
}
{
  const {turnPoint,turnTest}=TwinMoments;
  const plan=turnTest({turnTrial:'1/500'});
  assert.deepEqual(plan.all.map(x=>x.firstReward),[14,15,16,17,19,25]);
  assert.deepEqual(plan.all.map(x=>String(x.penalty)),['1/12','1/6','1/4','1/3','1/2','1']);
  assert.deepEqual([plan.need,plan.certify,plan.measure],[50,38,75]);
  eq(plan.margin,'131/128000');
  eq(turnPoint(6,12,13),-1);
  eq(turnPoint(6,12,25),1);
  eq(turnPoint(6,12,1),1);
  eq(turnPoint(6,1,2),'-1/12');
  eq(turnPoint(6,2,'10000000000000000000000000000000000000000000000002'),0);
  for(const a of plan.all) {
    // The original angles and the exact residue calculation must agree.
    const freq=Array.from({length:a.period},(_,i)=>i).filter(i=>2*i<a.period && i%(a.period/a.step));
    assert.equal(freq.length,6);
    for(let d=0;d<=2*a.period;d++){
      const expected=freq.reduce((s,i)=>s+Math.cos(d*2*Math.PI*i/a.period),0)/6;
      assert(Math.abs(expected-turnPoint(6,a.step,d+1).num())<1e-12);
    }
  }
  for(const k of ['16','1048576','1048584','1e300']){
    for(const b of [0,1,10,12,256,4096]){
      const options={turnK:k,turnBits:b};
      const z=turnTest(options);
      for(const [name,fee] of [['certify','over'],['measure','under']]){
        const j=z[name];
        assert(turnTest({...options,turnM:j}).row[fee].cmp(z.tolerance)<=0);
        assert(turnTest({...options,turnM:j-1}).row[fee].cmp(z.tolerance)>0);
      }
    }
  }
  assert(turnTest({turnK:'16'}).row.overAbsent);
  assert(!turnTest({turnK:'16'}).row.underAbsent);
  assert.equal(turnTest({turnTrial:'1/1024'}).status,'inconclusive');
  assert.equal(turnTest({turnTrial:'0.0009765625000001'}).status,'sufficient');
  assert(!plan.infinitudeProved&&!plan.rangeApplicableToFiniteX);
  for(const z of [{turnStep:5},{turnM:0},{turnM:16384},{turnBits:-1},{turnK:'17'},{turnFactors:'0'},{turnFactors:'3.5'}])assert.throws(()=>turnTest(z));
}
console.log('Sharp penalties, rotated grids and the two reading budgets passed.');
