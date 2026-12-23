/* Search the two paper tables with the same exact arithmetic as the worksheet.
   Every incumbent is retained. A trial can never overwrite the reference result. */
(() => {
'use strict';
const {F,q,run,inputs}=Twin;
const {axes,only,context}=TwinScenario;
const {rows,shapes}=TWIN_DATA;
const split=s=>s?s.split(' '):[];
const zero=q(0),one=q(1);
const display=x=>{
  if(x==null)return 'None';
  if(typeof x==='string')return x;
  if(x.d===1n&&String(x.n).length<=16)return String(x.n).replace(/\B(?=(\d{3})+(?!\d))/g,',');
  const {mantissa,power}=x.scientific();
  if(power>12||power< -4)return mantissa.str(9)+'e'+power;
  return x.str(13).replace(/(\.\d*?)0+$/,'$1').replace(/\.$/,'');
};
const pack=x=>({text:display(x),exact:typeof x==='string'||x==null?null:String(x)});
const changed=(x,y)=>x==null||y==null||typeof x==='string'||typeof y==='string'?x!==y:!!x.cmp(y);
const profiles={};
// Each domain is local to its objective. Varying x, a, j, v, or a sample
// size in order to shrink the question is deliberately excluded.
function goal(ids,dir,keys,need,unit='',kind='trial'){
  for(const id of split(ids)){
    if(profiles[id]||!rows[id])throw Error('Duplicate or unknown sweep target '+id);
    profiles[id]={dir,keys:split(keys),need,unit,kind};
  }
}
goal('E1',1,'','A higher lower sum needs new counted blocks or a finer enclosure. Total counts do not fix reciprocal weights.');
goal('E2',-1,'width overlap tail','Certify a narrower interval, more overlap or a smaller tail. Width zero is impossible at the fixed decimal endpoint.');
goal('E3',-1,'width overlap','Justify the upper endpoint and overlap jointly for the same sum.');
goal('E4',-1,'width','Prove the partial sum lies in the reduced interval. Zero width is impossible at the fixed decimal endpoint.');
goal('E5',0,'','This is an exact count through a fixed cutoff. Extending the cutoff changes the question.');
goal('E6',-1,'','A shorter admissible 34-mark pattern or a valid score for fewer marks would be needed. An isolated-weight budget by itself cannot lower the gap.','','shape');
goal('E7',-1,'list','Prove a universal 34-mark selection at the shorter length. A 166-point counterexample rules out all smaller lengths.');
goal('E8',1,'list','A shorter selection theorem improves this count at the same maximum gap. Length 181 is available.');
goal('E9',-1,'','The 34-mark construction reaches the proved minimum width within multiples of six. The multiplier a stays fixed.','','shape');
goal('E10',1,'','The long-gap theorem supplies a sufficiently small positive constant. It gives no numerical family to optimize.');
goal('E11 E12 E13 E14 E15',-1,'','Reduce the diameter while keeping 34 admissible marks and the same prime-factor cutoff for every difference.','','shape');
goal('E16',1,'scoreChange','Prove the stronger numerator estimate at the original cost.','ppm');
goal('E17',1,'scoreChange weightChange','Prove the numerator and denominator at the same weights.','ppm');
goal('E18',-1,'scoreChange','The loss uses the original rounded score. A positive numerator shift needs proof.');
goal('E19',1,'','Extending the exponent requires distribution for the same factorization and weights.');
goal('E20',-1,'ceilingShift','Establish the smaller upper coefficient for all sufficiently large cutoffs.','× H');
goal('E21',1,'credits credit3','The two proved correction terms can be used together, up to their full value.','× H');
goal('E22',1,'credits credit3','Use the supply and the matching exclusion charge. The worksheet already rounds the refined charge outward.','× H');
goal('E23',1,'credits credit3','Use the correct charge for this narrower factor cutoff.','× H');
goal('E24',-1,'','Improve the error exponent at the same two bases on the same restricted pool. Enlarging the base set changes which primes are rejected.');
goal('E25',1,'','A positive count on unbounded intervals needs simultaneous estimates on those intervals. The current unsigned bounds admit zero twins.','× H','target');
goal('E26',-1,'','The input size is fixed. A smaller bound needs a sharper error theorem for base 2.');
goal('E27',1,'','Enlarge the uniform range of bases while retaining the same error at fixed x.');
goal('E28',0,'','The stated order of growth already has the maximal exponent one. A quantitative refinement needs a new theorem.');
goal('I1',1,'','Counting pairs in at most 30 residue classes forces four coincidences among 34 marks. More needs an additional restriction.');
goal('I2 I4',1,'bulk','An increase beyond six through 208 needs a stronger recurrence result. The maximum gap stays fixed.');
goal('I3',0,'','Exactly two residues modulo 73 are forbidden for endpoints a distance 156 apart.');
goal('I5 I6',1,'','These are counts of distinct labels under the gap hypothesis. More copies of a label do not create another label.');
goal('I7 I8 I9',1,'k','Any fixed repetition count works sufficiently far out under the gap hypothesis. More copies may move the applicable interval.','','scale');
goal('I10',1,'scoreChange weightChange','A higher required weight needs the matching score estimates.','ppm');
goal('I11',-1,'','Hold the interval and the exclusion radius fixed. A new packing argument would be needed for a smaller seat count.');
goal('I12',1,'','The auxiliary square is a fixed lower bound in ppm. Dividing it by a smaller I10 inflates a ratio without improving this bound.','ppm');
goal('I13',-1,'stages','Minimize the finite count at fixed x. A lower count does not improve the asymptotic exponent 34.','starts','finite');
goal('I14',-1,'credits credit3 ceilingShift','Find the first multiplier with strictly positive room before rejection. The test still needs a bound on actual rejections.','×');
goal('I15',-1,'','A different block index changes the input range. Improve the block estimate at the same index.');
goal('I16',-1,'','A sharper many-base error must use the same menu. Two-base rejections cannot be substituted.');
goal('I17',-1,'','Improve the false-pass bound on the same input range and screening experiment.');
goal('I18',-1,'errors debit','Prove a lower error ceiling and cost per error on the same disjoint windows.');
goal('I19',0,'','Every fixed positive repetition count is already covered. There is no largest finite choice.');
goal('I20',1,'stages','Compare leading coefficients only. The finite boundary terms are included separately in I13.','×','finite');
goal('I21',1,'scoreChange weightChange','Maximize the allowed smooth weight. To exclude isolated starts one must also prove their actual cost is within budget.','ppm');
const ids=Object.keys(rows);
if(ids.length!==Object.keys(profiles).length||ids.some(id=>!profiles[id]))throw Error('A paper row is missing its sweep objective.');
const primes=[2,3,5,7,11,13,17,19,23,29,31];
function pattern(source,marks) {
  const pts=[...marks].sort((x,y)=>x-y);
  if(pts.length!==34||new Set(pts).size!==34||pts.some(x=>!Number.isSafeInteger(x)||x<0)||
    primes.some(p=>new Set(pts.map(x=>x%p)).size===p))throw Error('Invalid 34-mark witness '+source);
  let limit=1;
  for(let i=1;i<34;i++)for(let j=0;j<i;j++){
    let n=pts[i]-pts[j];
    for(let d=2;d*d<=n;d++)while(n%d===0){n/=d;limit=Math.max(limit,d);}
    limit=Math.max(limit,n);
  }
  return {source,limit,six:pts.every(x=>(x-pts[0])%6===0),span:pts[33]-pts[0]};
}
const patterns=shapes.map(x=>pattern(x.source,x.marks));
const cutoffs={E11:31,E12:37,E13:41,E14:43,E15:47};
const widths={E6:156,E11:2880,E12:1320,E13:1080,E14:456,E15:336};
const binding={ceilingShift:'a',credits:'l',credit3:'l'};
function metric(id,r){
  if(id==='I12')return r.trace;
  if(id==='I14')return r.multiplier==null?null:q(r.multiplier);
  if(id==='I19')return rows[id].value;
  if(id==='I1')return q(34-(31-1));
  if(id==='I3')return q(73-new Set([0,156%73]).size);
  if(id==='E5')return q('7237518093734545');
  if(Object.hasOwn(widths,id))return q(widths[id]);
  if(Object.hasOwn(r.rates,id))return r.rates[id];
  return rows[id].value;
}
const better=(x,y,dir)=>x!=null&&(y==null||dir*x.cmp(y)>0);
const direction=dir=>dir>0?'larger':dir<0?'smaller':'fixed';
function shapeResult(id,r){
  const set=patterns.filter(p=>id==='E9'?p.six:p.limit<=(cutoffs[id]??Infinity));
  if(!set.length)throw Error('No stored pattern for '+id);
  const win=set.reduce((a,b)=>b.span<a.span?b:a);
  const v=q(win.span).mul(id==='E9'?r.s.scale:1);
  return {v,win,eligible:set.length};
}
// Any successful comparison retains its full exact fraction and all effects
// on the other worksheet values. A changed effect can be worse, or neutral.
function effects(r,z,id){
  const out=[];
  for(const k of ids){
    if(k===id)continue;
    const before=metric(k,r),after=metric(k,z);
    if(!changed(before,after))continue;
    out.push({id:k,from:pack(before),to:pack(after),direction:direction(profiles[k].dir),
      better:better(after,before,profiles[k].dir)});
  }
  return out;
}
function changes(s,patch){
  return Object.entries(patch).filter(([k,v])=>s[k]!==v).map(([k,v])=>({
    key:k,name:axes[k][0],from:s[k],to:v,before:axes[k][4](s[k]),after:axes[k][4](v)
  }));
}
function evidence(patch) {
  for(const [k,v] of Object.entries(patch)){
    if(k==='width'&&v<100||k==='list'&&v<181||k==='bulk'&&v>6||
      k==='tail'&&v<0||k==='scoreChange'&&v>0||k==='weightChange'&&v<0||
      k==='ceilingShift'&&v<0||['errors','debit'].includes(k))return false;
  }
  return true;
}
function search(request={}){
  only(request,['method','pins','inputs','bounds','second','third']);
  const {bounds={},second={},third={},...args}=request;
  const {r,direct,pins}=TwinScenario.evaluate(args);
  const memo=new Map([['',r]]);
  function get(patch){
    const k=Object.keys(patch).filter(a=>patch[a]!==r.s[a]).sort().map(a=>a+'='+patch[a]).join('&');
    if(!memo.has(k))memo.set(k,run({...r.s,...patch}));
    return memo.get(k);
  }
  const core=TwinJoint.solve(bounds,second,r.cap);
  const levels=[],chosen=TwinJoint.validThird(third);
  const middle=chosen.middle==null?TwinJoint.middlePrices.map((_,i)=>i):[chosen.middle];
  for(const i of middle){
    const c=TwinJoint.levels(core,{...third,middle:i});
    for(const z of c.trials)levels.push({...z,middle:i});
  }
  const feasible=levels.filter(x=>x.status!=='contradiction');
  const winner=feasible.reduce((v,x)=>!v||x.minimum.cmp(v.minimum)>0?x:v,null);
  const strict=feasible.filter(x=>x.fourFactors);
  const frontier=strict.reduce((v,x)=>!v||x.margin.cmp(v.margin)>0?x:v,null);
  const multipliers=direct?[1]:pins.m!=null?[pins.m]:TwinTargets.multipliers;
  const tests=multipliers.map(m=>{
    const z=TwinTargets.assess(m===1?r:get({m}),m===1,pins.r);
    return {m,fits:z.fits,lower:pack(z.lower),upper:pack(z.limit),issues:z.issues};
  });
  function objective(id){
    const p=profiles[id],row=rows[id],local=context(id,r);
    const start=id==='E25'?zero:metric(id,r);
    let best=start,patch={},picked=r,n=0,choices=1,kind='fixed',detail=p.need;
    const keys=p.keys.filter(k=>!(binding[k]&&pins[binding[k]]!=null)&&
      !(id==='E22'&&pins.c!=null)&&!(id==='I14'&&pins.c!=null&&k!=='ceilingShift'));
    function visit(at,x){
      if(at===keys.length){
        const z=get(x),v=metric(id,z);n++;
        if((['E20','E21','E22','E23','I14'].includes(id))&&
            (pins.l!=null||pins.c!=null||pins.a!=null||pins.r!=null)&&
            TwinTargets.assess(z,direct,pins.r).fits===false)return;
        if(better(v,best,p.dir)){
          best=v;picked=z;patch=Object.fromEntries(Object.entries(x).filter(([k,t])=>t!==r.s[k]));
        }
        return;
      }
      const k=keys[at],[,lo,hi,step]=axes[k];
      // All controls here are monotone in each argument, including
      // outward rounding. The finite wheel has competing ceilings.
      const menu=k==='stages'?Array.from({length:hi+1},(_,i)=>i):[r.s[k],inputs[k],lo,hi];
      for(const v of new Set(menu))visit(at+1,{...x,[k]:v});
    }
    if(p.kind==='shape'){
      const {v,win,eligible}=shapeResult(id,r);
      n=choices=patterns.length;kind='retained';
      detail=eligible+' eligible out of '+n+' stored patterns. Best witness: '+win.source+'. '+detail;
      if(better(v,start,p.dir)){best=v;kind='witness';}
    }else if(id==='E25'){
      n=choices=levels.length;
      if(winner&&winner.minimum.cmp(0)>0){
        best=winner.minimum;kind='trial';
        detail='Conditional floor at level '+winner.level+', middle option '+winner.middle+'. '+detail;
      }else if(!winner){kind='conflict';detail='All trial floors exceed the count ceiling. These conditions conflict. '+detail;}
      else{kind='retained';detail='Zero twins still fit the bounds. '+detail;}
    }else if(p.keys.length){
      for(const k of keys){const [,a,b,d]=axes[k];choices*=1+(b-a)/d;}
      if(!keys.length){kind='pinned';detail='The relevant values are pinned. '+detail;}
      else {
        visit(0,{});
        const moved=changed(best,start);
        kind=!moved?'retained':p.kind==='scale'?'scale':evidence(patch)?'available':'trial';
        if(moved&&kind==='available'&&['E22','E23','I14'].includes(id)&&
           (pins.a!=null||pins.c!=null||pins.l!=null||picked.s.ceilingShift<0))kind='trial';
      }
    }
    const delta=changed(best,start)&&start!=null&&best!=null?pack(best.sub(start)):null;
    return {id,title:local.title,reference:row.value,proof:row.proof+'.lean',status:kind,
      direction:direction(p.dir),unit:p.unit,start:pack(start),best:pack(best),delta,
      changes:changes(r.s,patch),patch,checked:n,domain:choices,
      effects:effects(r,picked,id),need:detail,scope:local.assumptions};
  }
  const results=ids.map(objective);
  const count=k=>results.filter(v=>v.status===k).length;
  const counts=Object.fromEntries(['available','trial','scale','retained','fixed','pinned','witness','conflict'].map(k=>[k,count(k)]));
  const series=r.W;
  const cheapest=series.reduce((a,b)=>b.retained.cmp(a.retained)<0?b:a);
  const slots=get({stages:series.indexOf(cheapest)});
  return {version:1,scenario:request,summary:{rows:results.length,external:results.filter(v=>v.id.startsWith('E')).length,
    internal:results.filter(v=>v.id.startsWith('I')).length,calculations:memo.size,patterns:patterns.length,counts},
    target:{provedFloor:pack(zero),nestedTrials:levels.length,conflicts:levels.length-feasible.length,
      bestTrial:winner?{minimum:pack(winner.minimum),level:winner.level,middle:winner.middle}:null,
      signedTest:frontier?{level:frontier.level,margin:pack(frontier.margin),errorAbove:pack(frontier.margin.mul(-1)),
        needs:'At the same level prove the signed error exceeds the threshold, and far products take at most 80% of the non-triple pool, on unbounded common intervals.'}:null,
      rejectionTests:tests,compatibleScales:tests.filter(t=>t.fits).map(t=>t.m)},
    finite:{exponent:r.s.exp,stages:slots.s.stages,count:pack(slots.selected.retained),
      bill:pack(slots.bill),budget:pack(slots.smooth),margin:pack(slots.smooth.sub(slots.bill)),
      note:'The price is a trial input for one interval. Passing the finite comparison does not prove recurrence.'},
    results,scope:'Each row keeps its incumbent. Trial optima use the indicated domain and may require different hypotheses. No claim of a new record or a proof of the conjecture.'};
}

// A bundle is a collection of compatible input changes, never an assignment
// to a downstream row. The calculator recomputes the latter from scratch.
// Treat every exact input as immutable once chosen. Re-search from that
// point to find consequences until no additional setting can improve a row.
function cascade(request={},selected=null,initial){
  const base=initial??search(request);
  if(selected!=null&&(!Array.isArray(selected)||selected.some(k=>!ids.includes(k))))throw Error('Choose table row IDs.');
  const wanted=selected==null?null:new Set(selected);
  const fixed={};const rounds=[];
  const args=o=>({method:o.method,inputs:o.inputs,pins:o.pins});
  const start=TwinScenario.evaluate(args(request));
  let cur=request,report=base;
  const conflicts=[];
  for(;;){
    const proposals={};
    for(const z of report.results){
      if((wanted&&!wanted.has(z.id))||!['trial','available'].includes(z.status))continue;
      for(const [k,v] of Object.entries(z.patch)){
        if(TwinScenario.axes[k]==null)throw Error('Unknown sweep input '+k);
        if(k in fixed&&fixed[k]!==v||k in proposals&&proposals[k].value!==v){
          conflicts.push('Incompatible values for '+axes[k][0]+'.');continue;
        }
        (proposals[k]??={value:v,from:[]}).from.push(z.id);
      }
    }
    if(conflicts.length||!Object.keys(proposals).length)break;
    const patch=Object.fromEntries(Object.entries(proposals).map(([k,p])=>[k,p.value]));
    const next={...cur,inputs:{...cur.inputs,...patch}};
    const candidate=TwinScenario.evaluate(args(next));
    const {pins,direct,r}=candidate;
    const problem=TwinTargets.assess(r,direct,pins.r);
    if(pins.c!=null&&pins.c.cmp(r.amount.sub(TwinTargets.feeLo))>=0)
      conflicts.push('The fixed retained floor exceeds the available supply after the exclusion price.');
    if(!candidate.solution.ok&&Object.keys(pins).length)conflicts.push('No simultaneous target satisfies the fixed inputs.');
    if(pins.r!=null&&problem.fits===false&&(pins.m!=null||direct))
      conflicts.push('The proposed rejections do not pass the selected test with these coefficients.');
    if(conflicts.length)break;
    const before=TwinScenario.evaluate(args(cur)).r;
    const step=changes(before.s,patch);
    if(!step.length)break;
    for(const k of Object.keys(patch)){
      if(k in fixed)throw Error('Repeated input at a fixed point.');
      fixed[k]=patch[k];
    }
    rounds.push({inputs:step.map(c=>({...c,sources:proposals[c.key].from})),effects:effects(before,r,'')});
    cur=next;
    report=search(cur);
  }
  const end=TwinScenario.evaluate(args(cur));
  const z=end.r;
  const impacted=effects(start.r,z,'');
  const delta=new Map(impacted.map(v=>[v.id,v]));
  const dependencies={E2:['E3'],E3:['E4'],E8:['E7'],E18:['E16'],E22:['E21'],E23:['E21'],
    I4:['I2'],I9:['I7','I8'],I10:['E17'],I14:['E20','E22'],I21:['I10']};
  const roots=new Set(Object.keys(fixed));
  const path=[];
  // Show the first pass by the amount of output it actually changes.
  const done=new Set();
  while(done.size<impacted.length){
    const frontier=impacted.filter(v=>!done.has(v.id)&&
      (dependencies[v.id]??[]).every(x=>!delta.has(x)||done.has(x)));
    if(!frontier.length)throw Error('Sweep explanation cycle.');
    path.push(frontier.map(v=>{
      const from=(dependencies[v.id]??[]).filter(k=>delta.has(k));
      const via=profiles[v.id].keys.filter(k=>roots.has(k)&&!from.some(key=>profiles[key].keys.includes(k)));
      return {...v,fromRows:from,fromControls:via};
    }));
    frontier.forEach(v=>done.add(v.id));
  }
  function diagnostics(z){
    return {firstMultiplier:pack(metric('I14',z)),roomAtNine:pack(F.headroom(9,z.cap,z.keep)),
      requiredCapAtNine:pack(F.needCap(9,z.keep,0)),requiredFloorAtNine:pack(F.needSupply(9,z.cap,0)),
      finiteBudget:pack(z.smooth),finiteSlack:pack(z.smooth.sub(z.bill)),weightMultiple:pack(z.multiple)};
  }
  return {status:conflicts.length?'conflict':'stable',conflicts:[...new Set(conflicts)],assumptions:fixed,
    rounds,path,scenario:cur,affected:impacted.length,improved:impacted.filter(x=>x.better).length,
    before:diagnostics(start.r),after:diagnostics(z),
    beforeScales:base.target.compatibleScales,afterScales:report.target.compatibleScales,
    trialFloor:report.target.bestTrial?.minimum??null,provedFloor:pack(zero),
    missing:'The trial scores supply no proof of a rejection ceiling, signed error bound or far share on unbounded intervals.'};
}
globalThis.TwinAuto={search,cascade,profiles,pattern,patterns,metric,display,shapeResult};
})();
