// Local read-only tools. Calculator data and proof targets come from the
// existing static assets. There is no network-backed calculator endpoint.
import '../../docs/data.js';
import '../../docs/engine.js';
import '../../docs/solver.js';
import '../../docs/scenario.js';
import '../../docs/research.js';
import '../../docs/joint.js';
import '../../docs/moments.js';
import '../../docs/surface.js';
import '../../docs/autosweep.js';
const {rows,verified}=TWIN_DATA,{q,F,inputs}=Twin;
const {only,axes,evaluate,correction}=TwinScenario;
const idList=Object.keys(rows);
const allowed=['method','inputs','pins'];
const object=(properties,required=[])=>({type:'object',properties,required,additionalProperties:false});
const enumOf=x=>({type:'string',enum:x});
const ids={type:'array',items:enumOf(idList),maxItems:49,uniqueItems:true};
const dec=description=>({type:'string',description,maxLength:96,pattern:'^(?:[0-9]+(?:\\.[0-9]*)?|\\.[0-9]+)(?:/[1-9][0-9]*)?$'});
const knobs= Object.fromEntries(Object.entries(axes).map(([k,[name,min,max,step]])=>[k,{type:'integer',minimum:min,maximum:max,multipleOf:step,description:name+(k==='loss'?' (omitted means unspecified. An explicit zero pins R to zero.)':' (default '+inputs[k]+')')}]));
const trial={
  method:{...enumOf(['window','direct']),description:'window compares y and my. direct uses one cutoff x.'},
  pins:object({m:{type:'integer',minimum:2,maximum:16,description:'Fixed multiplier for the window test.'},a:dec('E20 twin upper limit'),l:dec('E21 supply floor'),c:dec('E22 retained floor'),r:dec('Missing bound on rejected candidates per H(y) for windows or H(x) for direct. Decimal string.')}),inputs:object(knobs)};
const request=object(trial);
const strategyArgs=object({...trial,model:enumOf(Object.keys(TwinResearch.presets)),
  bounds:object(Object.fromEntries(TwinResearch.inputs.map(k=>[k,{type:'string',description:TwinResearch.definitions[k],
    maxLength:200,pattern:'^[-−]?(?:[0-9]+(?:\\.[0-9]*)?|\\.[0-9]+)(?:/[1-9][0-9]*)?$'}])))});
strategyArgs.properties.second=object(Object.fromEntries(TwinJoint.keys.map(k=>[k,{
  ...strategyArgs.properties.bounds.properties[k],
  description:'Filter B at exponent 4/15. '+TwinResearch.definitions[k].replace('^(1/4)','^(4/15)')
}])));
strategyArgs.properties.second.description='Pass {} for the proposal or supply custom bounds on the nested filter. The cap n is always shared. Joint results appear under combined.';
strategyArgs.properties.third=object({
  ...Object.fromEntries(['d','f','s','w'].map(k=>[k,{...strategyArgs.properties.bounds.properties[k],
    description:'Filter C at exponent 3/11. '+TwinResearch.definitions[k].replace('^(1/4)','^(3/11)')}])),
  error:{...strategyArgs.properties.bounds.properties.w,description:'Hypothetical lower bound on the signed error in forecast units. Defaults to zero for a stress test.'},
  middle:{type:'integer',minimum:0,maximum:10,description:'0 omits the extra 13/50 filter. 1–5 use its five direct estimates, 6–10 the optional box estimates.'}
});
strategyArgs.properties.third.description='Pass {} to sweep filter C with A and B. The result is a separate conditional calculation.';
const set=(name,description,inputSchema)=>({name,description,inputSchema,annotations:{readOnlyHint:true,destructiveHint:false,idempotentHint:true,openWorldHint:false}});
const countBound=description=>({type:'string',pattern:'^(0|[1-9][0-9]{0,39})$',description});
export const catalog=[
  set('twin_moments','Bound the number of primes p in (X,2X] with p+2 prime from weighted sums F(t) = sum of t^(Omega(p+2)-1) over those prime starts. Omega counts repeated factors. No prime enumeration. Output is conditional on the supplied observations and errors.',object({
    X:{type:'string',maxLength:512,description:'Integer X at least 16. Default 1e12.'},
    order:{oneOf:[enumOf(['auto','odd']),{type:'integer',minimum:0,maximum:127}],description:'Number of steps m. Use auto for centred recovery or odd for the original sign criterion. Each needs m+1 readings.'},
    rate:{type:'string',maxLength:512,description:'paper for 1/(2 ln ln X), or a positive rational at most 1/2.'},
    error:{type:'string',maxLength:512,description:'Common absolute error per sum, default zero.'},
    primeCap:{type:'string',maxLength:512,description:'Optional conditional upper bound on the number of starting primes. The automatic ceiling is min(floor(X/2),floor(2X/floor(log2 X))).'},
    lateOrder:{type:'integer',minimum:1,maximum:127,description:'Fixed odd step for the asymptotic test, default 1. Independent of the finite count.'},
    lateTerms:{type:'integer',minimum:1,maximum:64,description:'Number of overlapping bounds in the partial sum. Default 10.'},
    lateScale:{type:'string',maxLength:35,description:'Rate multiplier a in r = a / ln ln X. Default 1/2. Use up to 16 digits per numerator and denominator.'},
    scoreBounds:{type:'array',minItems:1,maxItems:64,items:{type:'string',maxLength:1100},description:'Proposed bounds on common late intervals. Each string has odd order, scale, upper bound on -H in M/L, and optionally a positive upper bound on the drop in M, separated by spaces.'},
    scoreTarget:{type:'string',maxLength:512,description:'Target y ≥ 0. Check whether the score list would force strictly more than y M/L twin pairs. Default 0.'},
    compositeBounds:{type:'array',minItems:1,maxItems:64,items:{type:'string',maxLength:548},description:'List of "scale upper-bound" strings for L times the composite drop divided by M. The bounds must hold simultaneously. The tally first tests joint feasibility in the adjacent-count model and then takes the strongest bound. Keep this independent of lateDrop and the finite observations.'},
    quarticA:{type:'string',maxLength:512,description:'Fixed screen. Keep p+2 if all prime factors exceed (2X+2)^(1/(4+a)), with 0 < a ≤ 1. Default a=0.01.'},
    quarticPpm:{type:'string',maxLength:512,description:'Proposed lower bound on hits per million survivors for arbitrarily large X. A hit has one or four prime factors, repeats included. E.g. 6. Leave blank to get the target.'},
    quarticR:{type:'string',maxLength:512,description:'Moving screen a=(ln X)^(-r). Set 0 < r < 1/3, e.g. 1/4. Cannot combine with quarticA or quarticPpm.'},
    quarticC:{type:'string',maxLength:512,description:'Proposed c in H/R ≥ c/(ln X)^(2r) on arbitrarily large intervals. Must strictly exceed 0.05556 to suffice. Defaults to r=1/4 when quarticR is omitted.'},
    fixedM:{type:'integer',minimum:2,maximum:512,description:'m fixed complete odd-grid readings, cutoff (2X+2)^(1/(2m+2)). Default 3.'},
    fixedTrial:{type:'string',maxLength:512,description:'Lower bound on S = 2 sum F_j / ((2m+1) M). Use this or fixedParts.'},
    fixedParts:{type:'string',maxLength:4096,description:'Space-separated simultaneous lower bounds on F_j/M for j = 1 through fixedM, e.g. ? -0.854 -0.854. Use ? for gaps. The full-grid fields needed and perMissing refer to all omitted terms. At m=3, next also checks the one- and two-term theorems. An omitted input can be unnecessary.'},
    fixedSignal:{type:'string',maxLength:512,description:'Lower bound on (F2 + 0.445 F3)/M, m = 3 only. Exclusive with fixedTrial and fixedParts. The sufficient threshold is -1.23445.'},
    turnM:{type:'integer',minimum:1,maximum:16383,description:'Number of equal cosine readings for scoring a neighbor by its factor count. Default 6.'},
    turnStep:{type:'integer',minimum:1,maximum:32766,description:'Stride q dividing 2*turnM. Defaults to 2*turnM, the longest delay before a composite is rewarded.'},
    turnFactors:{type:'string',maxLength:512,description:'Positive integer number of factors, counting repeats, for the trial neighbor. Default 25.'},
    turnK:{type:'string',maxLength:512,description:'Scale K = 8 floor(4 ln ln X)+16, a multiple of 8, for planning the cost. Default 1048576.'},
    turnBits:{type:'integer',minimum:0,maximum:4096,description:'Choose b to allow error 2^(-b) + 1/ln X in units of M for sufficiently large X. Default 10.'},
    turnTrial:{type:'string',maxLength:512,description:'Hypothesis for arbitrarily late intervals on the average score divided by M, at the one-sided plan (q=2m). Must exceed 2^(-b) to force a positive count.'},
    screenM:{type:'integer',minimum:1,maximum:4503599627370495,description:'Trial number of cosine samples. Allow factor counts 1 through 2m+1. Default 2.'},
    screenTotal:{type:'string',maxLength:512,description:'Total after excluding small factors. Required with screenRows. Applies to the signed histogram only.'},
    screenEta:{type:'string',maxLength:512,description:'Absolute uncertainty in screenTotal. Defaults to zero.'},
    screenError:{type:'string',maxLength:512,description:'Absolute uncertainty per signed row or cosine reading. Defaults to zero.'},
    screenRows:{type:'string',maxLength:65536,description:'Kept minus removed on each successive halving of the bins, starting from 1 through 2m+1. Use a space-separated score, lo:hi overriding the error, or ? for an omitted row. Example with m=2 and total 14 is -2 0 -1.'},
    screenBound:{type:'string',maxLength:512,description:'Independent lower bound for 2 times the nonzero half-circle sum divided by (2m+1) M for m=floor(4 ln ln X)+1 on arbitrarily late intervals. Hypothetical.'},
    divisorFunds:{type:'string',maxLength:512,description:'Lower bound on the small divisor model in units of M / (log X)^j. Signed decimal or fraction.'},
    divisorBill:{type:'string',maxLength:512,description:'Upper bound on the signed charge for proper divisors above D, in the same units and after the same optional baseline subtraction.'},
    divisorTarget:{type:'string',maxLength:512,description:'Target twin count to exceed in these units. Defaults to zero.'},
    divisorPower:{type:'integer',minimum:0,maximum:Number.MAX_SAFE_INTEGER,description:'Fixed exponent j of log X in the divisor test. Defaults to zero.'},
    siftFull:{type:'string',maxLength:512,description:'Upper bound in M on two-factor neighbors with smaller factor above Y^(1/3), Y = 2X+2.'},
    siftHalf:{type:'string',maxLength:512,description:'Upper bound in M on two-factor neighbors with smaller factor in (Y^(1/10), Y^(1/3)].'},
    siftDrops:{type:'array',minItems:1,maxItems:64,items:{type:'string',maxLength:548},description:'Simultaneous scale and drop bounds on the same intervals as the smaller-factor caps. One string per line, such as 1/2 0.2. Units are M/L.'},
    siftGain:{type:'string',maxLength:512,description:'Lower bound on excluded misses plus half of the half group in units of M. Useful only together with siftDrops.'},
    siftTotal:{type:'string',maxLength:512,description:'Upper bound in M on the union of the full and half groups on the same intervals. Use alone or together with either group.'},
    compositeDrop:{type:'string',maxLength:512,description:'Trial upper bound on L * [F(a/L) minus F(a/(2L))] / M for arbitrarily late intervals. Only composite neighbors contribute. Independent of lateDrop, which is in units of M.'},
    compositeScale:{type:'string',maxLength:512,description:'Fixed scale a for the composite-only test. Default 1/2.'},
    compositeTerms:{type:'integer',minimum:1,maximum:64,description:'Use pair indices 1 through n+1 in the composite-only test. Default n=11.'},
    lateDrop:{type:'string',maxLength:512,description:'Optional strictly positive upper bound on [H_(m-1)(r) minus H_(m-1)(r/2)] / [(2^m - 1) M] holding on the same late intervals as the trial deficit. At m=1 this is [F(r) minus F(r/2)] / M.'},
    deficit:{type:'string',maxLength:512,description:'Trial upper bound on -H_m in units of M / ln ln X along arbitrarily late intervals. Omit for the threshold only.'},
    factorIndex:{type:'integer',minimum:0,maximum:127,description:'k for the combined lower bound on k+1 and k+2 prime factors. Default 0.'},
    sums:{type:'array',maxItems:128,items:{type:'string',maxLength:512},description:'In order F(r), F(r/2), ..., F(r/2^m) as decimal strings or fractions. Omit to plan the test.'}
  })),
  set('twin_census','How much discrepancy can the Brun tests tolerate? Separate from slider assumptions. At each block boundary measure cumulative true minus reported counts since the start of that decade. E1 needs absolute bounds, upper bounds on position totals and a starting lower sum. E2 needs only one-sided upper bounds on discrepancies, the upper starting sum and the series estimate. A failed test is inconclusive.',object({extension:{type:'string',enum:['none','total','blocks'],description:'Lower bound past 10^19. Use no data, a total at the final endpoint, or 20 separate block bounds (default).'},pairs:countBound('Minimum pairs in the extra interval if extension is total. Defaults to 41389777370.'),tailModel:{type:'string',enum:['prior','integral','product'],description:'Tail estimate for blockUpper and exactUpper. Defaults to product. All three need analytic inputs.'},a:countBound('First decade, from 10^17. Default 0.'),b:countBound('Second decade, from 10^18. Default 0.'),ends:{type:'boolean',description:'Assume exact decade totals for E1.'},four:{type:'boolean',description:'Assume the four-level summation model for E1.'},digits:{type:'array',items:{type:'integer',minimum:0,maximum:35},minItems:3,maxItems:3,description:'Optional retained leading digits of the three position totals, up to 31,33,35. Try [10,12,12] for both endpoints. The extra E2 test requires exact counts and zero discrepancies.'}})),
  set('twin_bounds','Search all 49 bounds, assumptions, proof files, citations and typed links. Omit filters for a compact overview. Add details for full records.',object({ids,query:{type:'string',maxLength:160},details:{type:'boolean'}})),
  set('twin_research','List missing estimates with their populations, direction, normalizations, literature queries and how to test a candidate. Includes every adjustable control.',object({})),
  set('twin_strategy','Find the least possible twin count for six simultaneous constraints on one fourth-root-sifted interval. Use second:{} to combine the 1/4 and 4/15 filters. Use third:{} to sweep the 3/11 estimates and optionally the 13/50 ones. Return matching examples, strict cutoffs, conflicts with E20 and literature leads. The estimates are hypotheses. Omit bounds to see what needs proving.',strategyArgs),
  set('twin_targets','Hold any combination of values fixed. Return exact feasible ranges, one simultaneous target, one-at-a-time sensitivities, or minimal pin releases. Require exact decimal strings for a,l,c,r. Never establishes an analytic input.',request),
  set('twin_calculate','Recalculate all worksheet values, including the seven detail panels and full small-prime prefix chart. Optionally select row IDs. Results are trials, not proofs.',object({...trial,ids,includePrefixes:{type:'boolean'}})),
  set('twin_compare','Compare up to 32 independent scenarios with the starting values. Shows signed changes in each row and in the rejection and gap budgets. Include only compatible hypotheses.',object({scenarios:{type:'array',minItems:1,maxItems:32,items:request},ids},['scenarios'])),
  set('twin_autosweep','Search all 49 table rows independently and together, retaining fixed inputs. Recompute downstream values to a fixed point. What-if improvements are conditional. Pass assumeIds to combine only the proposed changes from those rows.',object({...trial,bounds:strategyArgs.properties.bounds,second:strategyArgs.properties.second,third:strategyArgs.properties.third,assumeIds:ids})),
  set('twin_sweep','Return a chart for any slider. Each point is an independent calculation. maxPoints defaults to 120, endpoints included. Reports the trial target and requested rows.',object({...trial,axis:enumOf(Object.keys(axes)),maxPoints:{type:'integer',minimum:2,maximum:512},ids},['axis']))
];
const main='https://github.com/mingusb/twin-primes/blob/main/';
const baseline=Twin.run();
const units={
  E16:'ppm',E17:'ppm',I10:'ppm',I12:'ratio of 5502.96253 ppm to I10',I20:'factor',I21:'ppm',
  I13:'finite trial starts',I11:'capacity',I15:'explicit bound at chosen j',I18:'total cost',I19:'copies K',
  E9:'evaluated at the chosen a',I14:'first positive allowance in [2,16] before rejections',I4:'at chosen gap cutoff',
  E22:'multiple of H(x)',E21:'multiple of H(x)',E20:'multiple of H(x)',E23:'multiple of H(x)'};
const own=(o,k)=>Object.hasOwn(o,k);
function label(n){
  const x=q(n),s=x.str(12).replace('−','-').replace(/(\.\d*?)0+$/,'$1').replace(/\.$/,'');
  if(!x.n||s!=='0')return s;
  const a=x.n<0n?x.mul(-1):x;
  let exp=String(a.n).length-String(a.d).length;
  if(a.cmp(q('1e'+exp))<0)exp--;
  return x.div(q('1e'+exp)).str(8).replace('−','-')+'e'+exp;
}
const value=x=>x==null?null:{approx:label(x),exact:String(x)};
function bounds(s){return {lower:value(s.lo),upper:value(s.hi),lowerStrict:s.left,upperStrict:s.right};}
const map=(o,fn)=>Object.fromEntries(Object.entries(o).map(([k,v])=>[k,fn(v,k)]));
const changed=(u,v)=>u==null||v==null?u!==v:!!q(u).cmp(v);
function list(ids=idList) {
  if(!Array.isArray(ids)||ids.length>49||ids.some(id=>!idList.includes(id)))throw Error('Invalid row selection.');
  return ids;
}
const condition=direct=>direct?'r < c, R(x) ≤ r H(x) for arbitrarily large x.':'r < m c − a, R(my) ≤ r H(y) for arbitrarily large y.';
const verdict=z=>z.precisionLimited?null:z.ok;
const feasibilityText=z=>z.precisionLimited?'The certified enclosure is too wide to decide these pins.':z.ok?'Some simultaneous choice of unpinned targets fits the rejection arithmetic.':'No simultaneous choice of unpinned targets fits the rejection arithmetic.';
const warnings='The rejection coefficient must exceed max(0, m(l − stripDebit − a)), with m=1 for direct. The inputs need independent proofs for the indicated populations and scales. A numerically consistent scenario is not a proof. The gap-154 calculation is separate.';
const effective=vars=>Object.fromEntries(allowed.filter(k=>own(vars,k)).map(k=>[k,vars[k]]));
function report(t){
  const {r,pins,direct,solution:z,link}=t;
  const m=direct?1:r.s.m,limit=direct?r.keep:r.head;
  const assessment=TwinTargets.assess(r,direct,pins.r);
  const trial={a:value(r.cap),l:value(r.amount),c:value(r.keep),r:value(pins.r),m,strictLimit:value(limit),
    lowerConsistency:value(assessment.lower),lowerStrict:true,arithmeticFits:assessment.fits,precisionLimited:assessment.precisionLimited,issues:assessment.issues,
    conjecturalComparison:{family:'q and 3q−2 both prime',assumed:false,lower:value(assessment.predicted),conflicts:assessment.below,source:'https://arxiv.org/pdf/math/0606088#page=5'},slack:pins.r==null?null:value(limit.sub(pins.r))};
  const a=TwinSurface.rejection(r,m,pins.r);
  trial.infinitude={m,limit:value(a.limit),normalizedLimit:value(a.normalizedCap),normalizedTrial:value(a.normalizedTrial),
    fixed:a.fixed,arithmeticFits:a.fits,slack:value(a.slack),proved:false,
    criterion:'R < m times E22 at arbitrarily large cutoffs with the same counting convention. The extra upper bound E20 checks consistency. For m > 1 the window test separately requires a twin inside (y, my].',
    proof:main+'calculator/JointReach.lean'};
  const common={condition:condition(direct),scope:warnings,link,trial,proved:false,feasible:verdict(z),feasibility:feasibilityText(z),pins:map(pins,String),stripDebit:value(TwinTargets.fee),stripDebitLower:value(TwinTargets.feeLo),precisionLimited:!!z.precisionLimited};
  if(!z.ok)return z.precisionLimited?common:{...common,minimalReleases:z.releases};
  return {...common,scales:z.scales,joint:map(z.value,(x,k)=>k==='m'?x:value(x)),jointSlack:value(z.test.slack),
    withPins:map(z.spans,a=>a.map(bounds)),otherTargetsHeld:map(z.local,(s,k)=>k==='m'?s:bounds(s))};
}
function all(t,ids,includePrefixes) {
  const {r}=t;
  const data={};
  for(const k of list(ids)){
    const entry=rows[k],x=r.rates[k];
    data[k]={...TwinScenario.context(k,r),paperTitle:entry.title,paper:entry.value,quantity:units[k]||'as named',
      trial:own(r.rates,k)?(x==null?'no positive allowance for m ≤ 16':value(x)):entry.value,
      changed:changed(x,baseline.rates[k])};
    if(k==='E9')Object.assign(data[k],{
      guaranteed:value(r.provenSix),conditional:value(r.rates.E9),
      guaranteedSource:main+'calculator/recurrence/SixGrid.lean',
      conditionalSource:main+'calculator/OneProgression.lean'
    });
    if(k==='E8')Object.assign(data[k],{
      guaranteed:value(r.fordSizes),conditional:value(r.rates.E8),
      guaranteedSource:main+'calculator/recurrence/Certified.lean',
      conditionalSource:main+'calculator/LastRows.lean'
    });
  }
  const extras=Object.fromEntries(['x','seats','room','slots','maxPrice','bill','smooth','count','short','reserve','P','T','V','viaT','viaP','residual','prime','cost','old','adjust','mass','safeMass','trace','multiple','amount','cap','keep','narrow','head','remaining','multiplier','possible','minKeep','lo','hi','top','overlap','tail','sum','loss'].map(k=>[k,value(r[k])]));
  extras.labelScope='Synthetic arithmetic only. The offered prime ceilings cannot hold on the required late intervals.';
  extras.selection={status:r.s.list<181?'unproved':'established selection',necessary:167,sufficient:181,unconditionalFloor:value(r.fordSizes),conditionalFloor:value(r.certifiedSizes),trialFloor:value(r.trialSizes),
    assumption:'The 34-mark and trial counts require the weighted prime estimate of Song and Yue. The 50-mark count is unconditional.',
    unconditionalProof:main+'calculator/recurrence/Certified.lean',source:main+'calculator/Selection.lean'};
  extras.filter={type:r.selected.usesBlock?'joint':'prefix',bestPrefixPrime:r.winner.p,prefixCount:value(r.selected.min),jointCount:value(r.selected.block),retained:value(r.selected.retained),source:main+'calculator/IntervalBound.lean'};
  extras.selectedLastPrime=r.selected.p;extras.bestLastPrime=r.selected.usesBlock?67:r.winner.p;extras.base2CorrectionApprox=correction(r.s.v);
  extras.pricePerStart=value(r.maxPrice.div(1000000));extras.smoothMarginPpm=value(r.smooth.sub(r.bill));
  extras.oldDisjointCost=value(r.rates.I18.mul(157));extras.oldTwoBaseBound=value(r.rates.I15.mul('20.8'));
  extras.paperComparisons=['prime','both'].map(mode=>{
    const r=Twin.paperRoute(mode);
    return {mode,E20:value(r.a),E21:value(r.l),E22:value(r.c),E23:value(r.narrow),
      deficitAtNine:value(r.gap9),roomAtTen:value(r.head10),provenInputs:false,
      pins:{a:r.a.str(15),l:r.l.str(15)},release:['c'],
      assumptions:'Improved grouped ceiling plus the signed, single-factor, remaining and triple product estimates. E22 and E23 also use separate exclusion bounds. Only both needs the additional subtraction.',
      proof:mode==='prime'?'calculator/SingleConclusion.lean':'calculator/CancelResult.lean'};
  });
  extras.grouped={baseline:value(r.groupBase),revised:value(r.groupSigned),windowBaseline:t.direct?null:value(r.groupHead),windowRevised:t.direct?null:value(r.signedHead),assumptions:'E20 grouped product transfer with the original or improved signed estimates. Uses this E22. No estimate of rejections follows.',proof:'calculator/GroupWindow.lean'};
  extras.sliderReadouts=Object.fromEntries(Object.entries(axes).map(([k,v])=>[k,v[4](r.s[k])]));
  extras.sliderReadouts.loss=t.direct||t.pins.r==null?'Unspecified':label(t.pins.r);
  extras.trialLoss=t.pins.r==null||t.direct?null:value(t.pins.r);
  if(!extras.trialLoss)extras.remaining=null;
  extras.inactiveControls=['m','loss'].filter(()=>t.direct);
  if(t.direct){extras.sliderReadouts.loss='Window only';extras.sliderReadouts.m='Window only';}
  const prefixes=includePrefixes?r.W.map(w=>({prime:w.p,survivors:w.t,modulus:String(w.q),residues:String(w.r),count:String(w.val),min:String(w.min),joint:w.block==null?null:String(w.block),retained:String(w.retained),factor:value(w.ratio)})):undefined;
  return {targets:report(t),rows:data,extras,prefixes,verified};
}
function compact(t,ids,deltaOnly=false){
  const {r,direct,pins}=t;
  const rowsOut={};
  for(const k of list(ids)){
    const v=r.rates[k],initial=baseline.rates[k];
    if(deltaOnly&&!changed(v,initial))continue;
    const {title,status,assumptions}=TwinScenario.context(k,r);
    rowsOut[k]={title,status,assumptions,trial:v==null?(own(r.rates,k)?null:rows[k].value):String(v),
      delta:v!=null&&initial!=null?String(v.sub(initial)):null,unit:units[k]};
  }
  const h=direct?r.keep:r.head;
  const assessment=TwinTargets.assess(r,direct,pins.r);
  return {link:t.link,rows:rowsOut,trialFits:assessment.fits,trialPrecisionLimited:assessment.precisionLimited,trialScope:'Only the rejection arithmetic is tested.',issues:assessment.issues,proved:false,feasible:verdict(t.solution),precisionLimited:!!t.solution.precisionLimited,scale:assessment.m,jointScale:t.solution.value?.m??null,jointThreshold:t.solution.ok?value(t.solution.test.limit):null,threshold:value(h),thresholdChange:value(h.sub(direct?baseline.keep:baseline.head)),trialSlack:pins.r!=null?value(h.sub(pins.r)):null,
    gapBudgetPpm:value(r.smooth),gapBudgetChange:value(r.smooth.sub(baseline.smooth)),gapCostPpm:value(r.bill),gapSlackPpm:value(r.smooth.sub(r.bill)),labelRoom:value(r.residual),brunUpper:value(r.sum),sApprox:correction(r.s.v)};
}
const research={
  missing:'For primes p ≤ x with p+2 = u q, q prime, u = 1 or prime and u^4 ≤ q^3, count partners failing either base 2 or 3. Need an upper bound for this count on an unbounded sequence. H(x) = 2 C2 x/log²x. A microscopic positive margin suffices if it is fixed. An upper bound on false passes does not bound rejections.',
  primary:'Use twin_strategy to isolate the unbounded-interval estimate that would rule out zero twins. Its six bounds use a different population from twin_targets.',
  directions:[
    {row:'F/P',improve:'Upper bound for the share of far products after removing triples from the rough partners.',search:['Chen theorem p+2 almost prime with two restricted prime factors upper bounds','switched sieve medium factor double sieve close semiprimes shifted primes']},
    {row:'D',improve:'Upper bound for three-factor partners with every factor above (2X+2)^(1/4).',search:['three almost primes switching Chen well factorable triply factorable weights']},
    {row:'S/U',improve:'Cancellation of Liouville signs after the fourth-root cutoff at order X/log² X.',search:['Liouville shifted primes rough numbers parity problem weighted sieve']},
    {row:'W',improve:'Upper bound on the signed score for survivors. Test whether a multiplicative function estimate applies with this cutoff.',search:['multiplicative functions shifted primes negative mean weighted parity sieve']},
    {row:'R',improve:'lower the rejection ceiling',search:['Chen primes almost primes semiprimes shifted primes excluding prime pairs','upper bound p+2 product of two primes restricted factors','Fermat pseudoprimes relative density shifted primes']},
    {row:'E22',pin:'c',improve:'raise the retained lower bound',search:['Chen theorem weighted sieve small factor almost twin primes','p+2 large prime factor r q admissible exponent']},
    {row:'E21',pin:'l',improve:'increase supply at the same normalization',search:['Chen prime constant double sieve well-factorable moduli Buchstab']},
    {row:'E20',pin:'a',improve:'lower twin limsup only for the window route',search:['twin prime upper bound sieve distribution level']},
    {row:'I15',improve:'finite threshold only. Already negligible in either limiting test.',search:['simultaneous pseudoprimes two bases semiprime']},
    {row:'I21',improve:'upper bound on actual isolated endpoint weight for 34 marks',search:['Maynard sieve two point correlations isolated pairs weighted primes']}],
  qualification:'Check hypotheses, cutoff convention, factor multiplicities, normalization and inequality direction in the source before assigning a pin. Distinguish no numerical link from a proof of impossibility.',
  source:main+'calculator/Export.lean',warning:warnings
};
function strategy(a){
  const model=a.model??'standard';
  if(!own(TwinResearch.presets,model))throw Error('Use a standard or proposal model.');
  const v=a.bounds??{};only(v,TwinResearch.inputs);
  for(const [k,x] of Object.entries(v))if(typeof x!=='string'||!x.trim())throw Error('Use a nonempty decimal or fraction string for '+k+'.');
  const trial={...TwinResearch.presets[model],...v},t=evaluate(effective(a));
  const z=TwinResearch.solve(trial,t.r.cap);
  const packed=obj=>JSON.parse(JSON.stringify(obj,(_k,x)=>x instanceof Twin.Q?value(x):x));
  const data=packed(z);
  if(a.second!=null||a.third!=null){
    const together=TwinJoint.solve(trial,a.second??{},t.r.cap);
    const {values,...subsets}=TwinSurface.sweep(together);
    if(a.third!=null)data.levels={
      ...packed(TwinJoint.levels(together,a.third)),
      menu:TWIN_DATA.tripleSweep,proof:main+'calculator/Chain.lean',
      limits:main+'calculator/ChenZero.lean',arithmetic:main+'calculator/close/Strip/LevelSweep.lean',
      read:'All trials are conditional. T, N, F, P, D and U in each row are a witness in the count relaxation. The same error floor is tested separately at each level. Positive results would need independent proofs. The main two-filter optimum is unchanged.'};
    data.combined={...packed(together),
    chenScope:{proof:main+'calculator/ChenBridge.lean',guide:main+'calculator/aggregate.md',
      count:'G counts prime p in (X,2X] with p+2 prime or exactly two prime factors both greater than p^(3/11).',
      rule:'For X >= 2048 and the supplied A far cap, require close count < closeOverGBelow times G. Given the close cap, G > gOverMAbove times M suffices. The cutoffs are null for an absent far cap or 100%. trialMargin separately assumes the unproved G/M lower bound 0.400547 and reports the signed margin for these caps. It does not enter the joint optimum.'},
    coverage:packed({...TwinSurface.inspect(together),subsets,
      proof:main+'calculator/Surface.lean',isolation:main+'calculator/Independence.lean',
      application:main+'calculator/ApplySurface.lean',definitions:TwinSurface.labels,
      note:'Each goal is a strict threshold on the named share or score. Missing estimates give null values. For shared inputs the A far cap is used first. A zero joint minimum leaves the question open.'}),
    scope:TwinJoint.scope,proved:false,proof:main+'calculator/Nested.lean',
    prices:packed(TwinJoint.comparePrices(trial,a.second,t.r.cap)),
    pricingNote:'Each line replaces only the h and d estimates in B, using finer regions and a common h. These are conditional calculations.',
    usage:'The top-level minimum and status refer to A alone. The combined fields use both. Compare gain with the better single-filter result.'};
  }
  const branch={far:'F/P',sign:'S/U',supply:'D',verify:'Verify each bound used for the same unbounded sequence of intervals.',review:'Recheck units and populations. E20 conflicts with these proposed bounds.'};
  return {...data,proved:false,infinitude:report(t).trial.infinitude,scope:TwinResearch.scope,definitions:TwinResearch.definitions,
    howToRead:'The improve cutoffs test whether a single new estimate could strictly raise this minimum. Targets f, s, w are strict upper cutoffs with the other two tests omitted. Shares are fractions. Negative count targets are infeasible. Equality can allow zero. All three baseline count estimates need proof.',
    priority:branch[z.next],literature:research.directions.slice(0,4),proof:main+'calculator/Strategy.lean',
    guide:main+'calculator/strategy.md',link:TwinScenario.url+TwinScenario.encode(t.direct,t.pins,t.settings,{research:trial,second:a.second,third:a.third})};
}
export function call(name,a={}){
  const tool=catalog.find(t=>t.name===name);
  if(!tool)throw Error('Unknown tool.');
  only(a,Object.keys(tool.inputSchema.properties));
  if(name==='twin_moments'){
    const result=TwinMoments.solve(a);
    const numeric=x=>{
      if(!(x instanceof Twin.Q))return x;
      const d=x.scientific();
      return {approx:d.mantissa.str(9).replace('−','-')+'e'+d.power,exact:String(x)};
    };
    return {...JSON.parse(JSON.stringify(result,(_k,x)=>numeric(x))),
      units:'coefficient multiplies M, floorCost multiplies M/(ln ln X) at comparisonOrder, the last available fixed odd order. Both bound deductions at the paper rate on sufficiently late intervals. late.margin is in units of M/(ln ln X) for fixed lateOrder and lateScale. late.original and late.paired apply to different scores. late.threshold includes the saving after paying for the supplied drop. With no drop bound, use the original score. The threshold is strictly below the full coefficient. Equality with the exact partial sum suffices. A null ceiling means the tail estimate needs more terms. Outside means a zero-twin table can meet the trial bounds in the adjacent-count model. Such a table need not describe actual integers. scoreSweep compares all odd orders and scales with optional caps, with a guaranteed count in M/L. A pair suffices. needsPair means no single input line clears the target on its own. Lower and upper enclose the supremal coefficient in this comparison model. composite.floor and threshold are strict lower approximations in units of M/(ln ln X). An input at or below floor is impossible on arbitrarily late intervals. The composite margin is in units of M. compositeSweep.best is the one-based line with the largest certified lower estimate. winner confirms separation from the other estimates. Only use the joint conclusion after excluding impossible or unresolved premises. A proposed upper bound still needs proof. sift.cap bounds the charge in units of M after reducing drops to one strict cap on all two-factor misses. With sift.strict the endpoint is excluded and equality of the cap to 0.343248 forces a positive count. The optional witness describes a real count model subject only to the reduced bounds. The input caps still need proof for arbitrarily large X. divisor.threshold is an exclusive upper limit on the charge ceiling, in units of M/(ln X)^j where j=divisorPower. Both signed inputs use the same baseline, dividing line 1 <= D <= X^0.49 and intervals. Equality is inconclusive. For j=0, mixedThreshold is the strict limiting threshold for a fixed upper bound on the separate mixed sum share as D grows. All these coefficients require proof on arbitrarily late intervals. adjacent.coefficient multiplies M (ln ln X)^k. These eventual bounds do not change finite counts.',
      scope:'quartic tests a hit-rate hypothesis. Fixed floor, rawFour, four and margin are in units of M. The refined ceiling four is rawFour times factor. Multiplying previousPpm by factor gives targetPpm. The exact fixed target admits equality. reduction is the fractional decrease on the same survivors. Moving limit is an excluded upper endpoint for the coefficient of M/(ln X)^(3r), conditional on c strictly exceeding target. No minimum usable X is supplied. rotated describes the stride scores, assuming d = Omega(p+2) minus one. Overcount and undercount power terms need an added 1/ln X and penalty/ln X respectively unless the indicated error is absent. The proposed lower bound on the normalized score is tested at the one-sided plan for q = 2m as K grows. It is independent of the example factor count. No finite interval is certified. fixed uses a separate screen. Over all surviving neighbors let F_j sum cos(2 pi j (Omega-1)/(2m+1)). fixed.needed is the minimum total bound on the remaining F_j/M sufficient under the displayed rule. All hypotheses must hold simultaneously for arbitrarily large X. An exact zero margin suffices by the strict sieve bound. No input is asserted to hold. screen.range is exact for nonnegative integer histograms subject to the submitted bounds. screen.minimaxReal is a separate worst case with common cosine errors. screen.test is an independent asymptotic implication. plan compares histograms on the first dyadic readings at the stated error and size ceiling. Inputs and any smaller user cap are conditional. The method does not prove that any interval contains twins without those inputs.',
      proof:['ShapeEquation','ShapeFigures','ShapeSheet','ShapeMoment','ShapeSaving','ShapeWindows','SlidePower','SlideSix','SlidePay','QuarticCost','SlideFloor','LiftCalibrate','LiftCount','LiftTables','LiftWorksheet','LiftGrowth','LiftVariance','LiftChoice','LiftOptimal','LiftNoisy','LiftStrict','LiftPlan','LiftMinimax','LiftAmbiguity','LiftExactSamples','ChenFactorial','SiftTotal','SiftMinimum','SiftHull','SiftData','SiftRebate','SiftBudget','SiftJoint','SiftThreshold','SiftReal','SiftFeed','SiftWorksheet','ChenGreedy','ChenInterval','ChenScore','ChenRule','ChenEnclosure','ChenRecursion','ProfileCutoff','PairedIdentity','PairedCrossover','PairedSelect','PairedFrontier','PairedPositive','CompositeRule','CompositeSheet','CompositeFloor','MultiExact','MultiFeasible','CrossRule','CrossExact','CrossSelect','CrossDigits','ChenWidth','ChenExample','MirrorCharges','MirrorBridge','MirrorUniform','MirrorConvert','MirrorWorksheet','ScreenCensus','ScreenLimit','ScreenRule','ScreenMinimax','ScreenThreshold','ScreenSharp','ScreenSigns','ScreenSpread','ScreenRotatedTest','ScreenTiltBound','ScreenShortGrid','ScreenExtremal','ScreenPriceExact','ScreenStrideBounds','ScreenStrideGoal'].map(n=>main+'research/gap-two/'+n+'.lean')};
  }
  if(name==='twin_census'){
    const r=Twin.census(a);
    return {...map(r,x=>x instanceof Twin.Q?{...value(x),approx:x.str(23)}:x),
      scope:'Sufficient tests under external data and series hypotheses. No census verified by this call.',
      proof:['CertifiedSignals.lean','SignalEdges.lean','BrunDigitOpt.lean','MeasuredSignals.lean','BrunWithoutWeights.lean','WheelUniform.lean','RightObserved.lean']};
  }
  if(name==='twin_autosweep'){
    const {assumeIds,...request}=a;
    const sweep=TwinAuto.search(request);
    return {sweep,combined:TwinAuto.cascade(request,assumeIds??null,sweep)};
  }
  if(name==='twin_strategy')return strategy(a);
  if(name==='twin_research')return {...research,controls:knobs,conditions:[condition(false),condition(true)]};
  if(name==='twin_bounds'){
    const term=String(a.query??'').toLowerCase().trim();
    const result=list(a.ids).map(k=>rows[k]).filter(r=>[r.id,r.title,r.value,r.about,r.proof,TwinScenario.context(r.id).assumptions,...r.reference].join(' ').toLowerCase().includes(term));
    return {rows:result.map(r=>a.details?{...r,...TwinScenario.context(r.id),source:main+r.proof+'.lean'}:{id:r.id,title:r.title,value:r.value}),matched:result.length};
  }
  if(name==='twin_compare'){
    if(!Array.isArray(a.scenarios)||!a.scenarios.length||a.scenarios.length>32)throw Error('Supply 1–32 scenarios.');
    return {warning:warnings,comparisons:a.scenarios.map(o=>compact(evaluate(o),a.ids,true))};
  }
  if(name==='twin_sweep'){
    const k=a.axis,t=effective(a);
    if(!own(axes,k))throw Error('Unknown axis.');
    const n=a.maxPoints??120;
    if(!Number.isInteger(n)||n<2||n>512)throw Error('Use 2–512 samples.');
    const [title,lo,hi,step]=axes[k],last=(hi-lo)/step,size=Math.min(n,last+1);
    if(t.method==='direct'&&['m','loss'].includes(k))throw Error('Window controls require the window method.');
    if(k==='m'&&t.pins?.m!=null||k==='loss'&&t.pins?.r!=null||k==='ceilingShift'&&t.pins?.a!=null||['credits','credit3'].includes(k)&&t.pins?.l!=null)
      throw Error('Release the overriding pin to sweep this axis.');
    const points=[];
    for(let i=0;i<size;i++){
      const x=lo+step*Math.round(last*i/(size-1));
      const row=compact(evaluate({...t,inputs:{...t.inputs,[k]:x}}),a.ids??[]);
      delete row.link;
      points.push({input:x,...row});
    }
    return {title,points,warning:warnings};
  }
  const t=evaluate(effective(a));
  return name==='twin_targets'?report(t):all(t,a.ids,a.includePrefixes);
}
