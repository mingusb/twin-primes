(() => {
'use strict';
const $=id=>document.getElementById(id);
const {F,q,run,inputs}=Twin,{rows,verified}=TWIN_DATA;
const base='https://github.com/mingusb/twin-primes/blob/main/';
const state={...inputs};
let active='all',picked='I20',filter='All',last;
const tidy=s=>s.replace(/(\.\d*?)0+$/,'$1').replace(/\.$/,'');
const commas=s=>s.replace(/\B(?=(\d{3})+(?!\d))/g,',');
function fmt(x,k=0,dir='nearest') {
  const z=q(x);
  const magnitude=Math.abs(z.num());
  if(magnitude>=1e12||z.n!==0n&&magnitude<.5*10**-k)return bigSci(z,dir);
  const [a,b]=z.str(k,dir).split('.');
  return commas(a)+(b?'.'+b:'');
}
const sup=n=>String(n).split('').map(v=>'⁰¹²³⁴⁵⁶⁷⁸⁹'[v]||'⁻').join('');
function sci(x){if(!x) return '0';const [m,n]=x.toExponential(3).split('e');return tidy(m)+' × 10'+sup(+n);}
function bigSci(x,dir='nearest'){
  const {mantissa,power}=x.scientific();
  return tidy(mantissa.str(3,dir))+' × 10'+sup(power);
}
function sciDown(x){return bigSci(x,'down');}
const {axes,plus}=TwinScenario;
const tabs={
 wheel:['Small primes','How many starts survive?','A start is the smaller prime in a pair 156 apart. Which small primes best limit the possible starts in one residue class?',
 ['exp','stages','price'],[['Shorter interval',{exp:18}],['Longer interval',{exp:68}]],
 'The width is illustrative. No estimate here says the asymptotic hypotheses hold at this size. The per-start weight is a trial value.',
 ['I20','I13','I11','I10','I21'],'I20',
 'C = min(prefix counts, 225 × 1690 × ⌈x / (10471 Q₄₃)⌉)',
 'For the 34 specified marks, Q′ is the original modulus Q multiplied by each additional prime. A is the product of the numbers of allowed residues. The full finite formula takes the smaller of the progression length and its sieve estimate. Here Z = 151, M = 151²⁸⁰ and the progression length wins. We retain the best prefix, including the empty prefix. From 67 on, a second theorem bounds each block of 10,471 consecutive positions by 225 survivors in any of the 1,690 classes through 43. It checks the primes from 47 to 67 jointly. We use the trivial ceilings P = T = x, lower twin count zero, radius 156, and one copy per label. A smaller upper count helps when the price per retained start is controlled.'],
 labels:['Repeated labels','What can we exclude?','A label specifies a range of gap sizes and the larger prime’s residue. Choose how often each label must occur.',
 ['k','pcap','tcap','twins'],[['One copy',{k:1}],['Three copies',{k:3}]],
 'Synthetic counts for testing the subtraction. The billion-scale ceilings are too small for the required late intervals. A nonnegative output here does not establish feasibility for primes.',
 ['I5','I6','I19','I7','I8','I9','I21'],'I19',
 'C = min(T − 75,275 − NK, P − 75,275 − 2NK) − V',
 'N = 591,387,840. T bounds starts with a gap at most one million, P bounds all prime starts and V is a lower bound on twin starts. If gaps through 154 stop recurring, V is eventually zero. The two ceilings switch at P − T = NK. This is a different interval experiment from the small-prime example.'],
 scores:['Gap weights','What does a better score buy?','Change the two certified score inputs and compare the ordinary and adjusted weights. One ppm is one millionth.',
 ['scoreChange','weightChange'],[['Paper inputs',{scoreChange:0,weightChange:0}],['Cheaper score',{weightChange:-30}]],
 'The original constants come from the paper. Changes are hypothetical. A larger target leaves room for a more expensive upper estimate.',
 ['E16','E17','E18','I10','I12','I21'],'I10',
 'S = 10⁶ (P / D − 1)',
 'The bounds P and D include the score tolerances. Divide their difference by 1.013366659. For I10 subtract six times the approximation allowance of 7 × 10⁻¹⁴. For I21 use the original quotient, multiply by 18,730 / 18,731 and deduct 18,732 allowances. This charges the approximation once. The required bound on the actual weight remains open.'],
 partners:['Prime partners','Where is there room for a twin?','Count primes p for which p + 2 has at most two prime factors. How many rejections and false positives can we afford?',
 ['m','credits','credit3','ceilingShift','loss'],[['Try 9×',{m:9}],['Try 10×',{m:10}]],
 'The comparison uses arbitrarily late intervals and a fixed multiplier. At arbitrarily large y a fixed positive margin covers the false passes. Rejections still need a bound.',
 ['E19','E20','E21','E22','E23','I14','E25'],'I14',
 'Strict upper limit for rejections = m L − T',
 'All terms are in units of the Hardy–Littlewood forecast H(y). L is E22 and T is E20. First compute E21 from the two disjoint savings, then subtract the exclusion charge. A positive difference leaves room for rejections. This test allows any fixed multiplier from two up. The slider shows two through sixteen. The conjecture would require a proof about losses at arbitrarily large scales.'],
 brun:['Brun’s constant','What changes the upper bound?','Add the reciprocals of both primes in each twin pair. Vary the precision and the amount already covered by the tail.',
 ['width','overlap','tail'],[['No overlap credit',{overlap:0}],['Full credit',{overlap:100}]],
 'Endpoint and overlap use the same 10¹⁹ cutoff. An actual improvement requires justified endpoints and a tail estimate for this exact sum.',
 ['E5','E1','E4','E3','E2'],'E2',
 'B ≤ upper endpoint − overlap + tail',
 'The lower endpoint is fixed. Width zero is impossible because 1/3 occurs once in the finite twin sum. The reference width equals the upper endpoint minus the lower one. The uncovered amount is E3. The displayed upper bound is rounded upward. This calculation alone does not give a weighted count at gap 156.'],
 sizes:['Gap sizes','How many different gaps?','Count different sizes of prime gaps that occur immediately after arbitrarily large gaps. Compare the Lean proof with two calculations that require more assumptions.',
 ['cut','list','bulk','scale'],[['Single deletion',{list:187}],['Current list',{list:181}]],
 'These counts have different hypotheses. A larger conditional count does not establish the same unconditional count.',
 ['E7','E8','E9','I2','I4'],'E8',
 'Proved ≥ max{⌊D / 290⌋, ⌈2403N / 115345⌉ − 1, ⌊(500D − 376000) / 142529⌋, M}',
 'D is the cutoff. Set N = ⌊(D + 2)/6⌋. M is 3,509 at cutoffs of at least one million and zero below. Two translated copies of a set of marks force extra sizes in both nonzero classes modulo three. The 34-mark projection also uses a weighted prime estimate. The separate I4 calculation assumes that all gaps up to 154 eventually disappear.'],
 errors:['Screening','What does a stricter test save?','Compare the explicit error bound for two bases with the cost of counting the same error in overlapping windows.',
 ['j','errors','debit','v'],[['First block',{j:15}],['Larger block',{j:40}]],
 'The two-base estimate is for restricted products. The base 2 growth result is unrestricted. The disjoint-window cost is a separate finite calculation.',
 ['E24','I15','I16','I17','I18','E26','E28'],'I15',
 'E ≤ 5 × 2¹³ʲ / (16j)     ·     Window cost ≤ E D',
 'Use j = ⌈(log₂ N) / 21⌉ ≥ 15 for the growth bound. In the separate disjoint-window example each error costs at most D, versus 157D with overlap. The real-valued correction s = v + log(v / 1024) − ¼ is shown as a decimal approximation for E26.']
};
function plot(series,labels,caption,focus,options={}) {
  const compact=$('chart').clientWidth<525;
  const W=compact?365:686,H=compact?227:209,L=compact?82:96,R=compact?19:23,T=16,B=36;
  const values=series.flat(),lo=options.zero?Math.min(0,...values):Math.min(...values),hi=Math.max(...values);
  if(!Number.isFinite(hi-lo)||Math.max(Math.abs(hi),Math.abs(lo))>1e300)
    return '<p>These magnitudes exceed the plot range. See All values for the exact comparison.</p>';
  const ext=Math.max(hi-lo,options.span||1e-9);
  const lower=lo-ext*.055,upper=hi+ext*.075;
  const X=i=>L+i*(W-L-R)/(labels.length-1);
  const Y=v=>T+(upper-v)/(upper-lower)*(H-T-B);
  const colors=['#99f3c6','#ffad72','#a9d3ff'];
  const fmtY=options.y||((v)=>Math.abs(v)>9999?sci(v):tidy(v.toFixed(2)));
  let svg='<svg class="plot" viewBox="0 0 '+W+' '+H+'" role="img" aria-label="'+caption.join(' and ')+'"><defs><linearGradient id="fade" x1="0" y1="0" x2="0" y2="1"><stop offset="0" stop-color="#92f5c6" stop-opacity=".21"/><stop offset="1" stop-color="#92f5c6" stop-opacity="0"/></linearGradient></defs>';
  for(let j=0;j<=4;j++) {
    const v=lo+(hi-lo)*j/4;
    if(j&&lo===hi)break;
    svg+='<path d="M'+L+' '+Y(v)+'H'+(W-R)+'" stroke="#345a57" stroke-dasharray="3 4"/><text x="'+(L-9)+'" y="'+(Y(v)+4)+'" text-anchor="end">'+fmtY(v)+'</text>';
  }
  if(lo<0&&hi>0)svg+='<path d="M'+L+' '+Y(0)+'H'+(W-R)+'" stroke="#d9eee3" stroke-opacity=".69"/>';
  const end=labels.length-1;
  const marks=[...new Set(Array.from({length:compact?5:7},(_,i)=>Math.round(i*end/(compact?4:6))))];
  for(const i of marks)svg+='<text x="'+X(i)+'" y="'+(H-9)+'" text-anchor="middle">'+labels[i]+'</text>';
  svg+='<path d="M'+X(focus)+' '+T+'V'+(H-B+3)+'" stroke="#c9f9de" opacity=".62" stroke-dasharray="5 4"/>';
  series.forEach((vs,m)=>{
    const d=vs.map((v,i)=>(i?'L':'M')+X(i)+' '+Y(v)).join('');
    if(m===0)svg+='<path d="'+d+'V'+(H-B)+'H'+L+'Z" fill="url(#fade)"/>';
    svg+='<path d="'+d+'" stroke="'+colors[m]+'" stroke-width="'+(m===0?2.9:2.15)+'" fill="none" stroke-linejoin="round"/>';
    for(let i=0;i<vs.length;i++)if(i===focus||vs.length<26&&m===0)
      svg+='<circle cx="'+X(i)+'" cy="'+Y(vs[i])+'" r="'+(i===focus?5:2.5)+'" fill="'+colors[m]+'" stroke="#082f31" stroke-width="1.5"><title>'+labels[i]+' · '+caption[m]+' '+fmtY(vs[i])+'</title></circle>';
  });
  return svg+'</svg><div class="legend">'+caption.map(c=>'<span>'+c+'</span>').join('')+'</div>';
}
const seq=(n,fn)=>Array.from({length:n},(_,i)=>fn(i));
const logLabel=n=>{if(Math.abs(n)>=300)return '10'+sup(Math.round(n));const k=Math.round(n),m=10**(n-k);return (Math.abs(m-1)<.01?'':tidy(m.toFixed(1))+'·')+'10'+sup(k);};
function chart(r) {
 const s=r.s;
 switch(active) {
 case 'wheel': {
   const count=Math.max(2,s.stages+1);
   const parts=r.W.slice(0,count);
   if(!s.stages) return plot([r.W.map(w=>Math.log10(w.val.num()))],r.W.map(w=>w.p||'Q'),['All cutoff options · no additions selected'],0,{y:logLabel});
   return plot([parts.map(w=>Math.log10(w.val.num())),parts.map(w=>Math.log10(w.retained.num()))],parts.map(w=>w.p||'Q'),['Count by last prime · log scale','Best count retained'],r.selected.usesBlock?8:r.selected.index,{y:logLabel});
 }
 case 'labels':return plot([seq(12,i=>(r.T.num()-75275-(i+1)*591387840-r.V.num())/1e9),seq(12,i=>(r.P.num()-75275-2*(i+1)*591387840-r.V.num())/1e9)],seq(12,i=>i+1),['From short gaps · billions','From all starts · billions'],s.k-1,{zero:true});
 case 'scores': {
   const c=seq(121,i=>q(i-60).div(10000000).add(F.capNew()));
   return plot([c.map(v=>F.score(r.prime,v).num()),c.map(v=>F.margin(r.prime,v,F.price()).num())],seq(121,i=>plus((i-60)/10)),['Score · ppm','Required weight · ppm by cost shift'],s.weightChange+60);
 }
 case 'partners':{
   if(sheet.invalid)return '';
   if(sheet.direct)return sheet.directChart(r);
   return plot([seq(15,i=>F.headroom(i+2,r.cap,r.keep).num()),seq(15,()=>r.trialLoss.num())],seq(15,i=>(i+2)+'×'),['Allowance by multiplier',s.assume?.r!=null?'Trial rejections':'Zero reference'],s.m-2);
 }
 case 'brun':return plot([seq(101,i=>1e6*F.full(r.top,r.overlap.mul(0).add(F.directDiscount().mul(i).div(100)),r.tail).sub('2.076').num())],seq(101,i=>i+'%'),['Upper bound above 2.076 · millionths by overlap credit'],s.overlap);
 case 'sizes':return plot([seq(134,i=>F.density(s.cut,167+i).max(r.certifiedSizes).num()),seq(134,()=>r.rates.I4.num()),seq(134,()=>r.fordSizes.num())],seq(134,i=>167+i),['34 marks · conditional','I4 · conditional','50 marks · proved'],s.list-167,{zero:true,y:v=>commas(String(Math.round(v)))});
 case 'errors':return plot([seq(86,i=>(13*(i+15)*Math.LOG10E*Math.LN2+Math.log10(5/(16*(i+15))))),seq(86,i=>(13*(i+15)*Math.LOG10E*Math.LN2+Math.log10(20.8*5/(16*(i+15)))))],seq(86,i=>i+15),['Two-base bound by j · log scale','Earlier bound'],s.j-15,{y:logLabel});
 }
}
function output(label,tag,value,unit,facts,explanation) {
  $('resultLabel').textContent=label;
  $('tag').textContent=tag;
  $('answer').innerHTML=value+'<small>'+unit+'</small>';
  $('facts').innerHTML=facts.map(([k,v])=>'<div><small>'+k+'</small><b>'+v+'</b></div>').join('');
  $('explain').innerHTML=explanation;
}
function calculate() {
  const r=last=run(sheet.view()),s=r.s;
  if(active==='all'){sheet.refresh(r);return;}
  for(const key of tabs[active][3])sheet.updateSlider($('in-'+key),key,$('out-'+key),r);
  const changed=sheet.direct||sheet.hasPins()||Object.keys(inputs).some(k=>state[k]!==inputs[k]);
  $('mode').textContent=changed?'What-if scenario':(active==='wheel'||active==='labels'||active==='errors'?'Illustrative inputs':'Paper baseline');
  $('reset').disabled=!changed;
  switch(active) {
    case 'wheel':
      output('Upper count in one class',r.selected.usesBlock?'Joint test · 47–67':r.winner.p?'Best cutoff · '+r.winner.p:'Original modulus',fmt(r.slots),'possible starts',[
        ['Without extra primes',fmt(r.W[0].val)],['Count reduced by',fmt(r.W[0].val.div(r.slots),1)+'×'],['Trial cost · ppm',fmt(r.bill,4)]],
        (r.bill.cmp(r.smooth)>0?'<strong>Above the target.</strong> ':'<b>Within the trial budget.</b> ')+
        'At this count, the smooth weight per start has a sufficient cutoff of '+sciDown(r.maxPrice.div(1000000))+' to meet '+fmt(r.smooth,8)+' ppm. '+
        (r.selected.usesBlock?'Testing five primes jointly improves the best prefix count of '+fmt(r.selected.min)+'.':r.winner.p!==r.selected.p?'More primes create more classes to count at the interval boundaries. The earlier cutoff wins.':'The selected cutoff is the best available here.')+
        ' A trial weight is not a proof.');
      break;
    case 'labels':
      output('Synthetic room in one class',r.viaP.cmp(r.viaT)<=0?'All starts limit':'Short gaps limit',fmt(r.residual),r.residual.cmp(0)<0?'incompatible inputs':'possible starts',[
        ['Short starts required',fmt(r.short)],['Long starts required',fmt(r.count)],['Total excluded',fmt(r.reserve)]],
        (r.residual.cmp(0)<0?'<strong>The supplied counts conflict.</strong> These ceilings cannot hold with the specified repetitions.':'<b>The smaller ceiling wins.</b> The short-gap count leaves '+fmt(r.viaT)+' starts and the all-prime count leaves '+fmt(r.viaP)+'.')+
        ' Each additional copy requires '+commas('591387840')+' more starts on each side. An interval large enough for one K may be too small for the next.');
      break;
    case 'scores':
      output('Required original weight','I10 · isolated pairs','&gt; '+fmt(r.safeMass,6),'ppm',[
        ['Original score',fmt(r.old,5,'down')+' ppm'],['Adjusted score',fmt(r.adjust,5,'down')+' ppm'],['Smooth budget',fmt(r.smooth,8)+' ppm']],
        '<b>'+fmt(r.multiple,2,'down')+'× the budget.</b> The auxiliary square costs over 5,502.96253 ppm for the full profile. A larger margin helps, but the calculation still needs an upper bound on the weight of the actual pairs. The smooth budget carries over to Small primes.');
      break;
    case 'partners': {
      if(sheet.invalid){
        output('Rejection arithmetic paused','Check inputs','Invalid input','Correct the fields in All values',[],
          'The last valid inputs are retained for reference. No result applies to the current edit.');
        break;
      }
      if(sheet.direct){
        const proposed=sheet.rejection;
        const t=TwinTargets.assess(r,true,proposed);
        const note=t.precisionLimited?'The certified logarithm enclosure cannot decide this comparison.':
          t.issues.includes('zero')?'R must be positive. The prime 13 gives a rejection.':
          t.issues.includes('pool')?'This E22 floor exceeds the supplied E21 after exclusions.':
          t.issues.includes('noInterval')?'The lower and upper limits leave no room for R.':
          t.issues.includes('consistency')?'The rejection limit is too small to agree with E20 and E21.':
          t.issues.includes('budget')?'The trial R meets or exceeds the retained floor. A strict margin is required.':
          proposed==null?'No direct rejection ceiling is pinned. Enter one in All values.':
          'The direct arithmetic fits. A proof still needs a bound for the rejections on an unbounded sequence of cutoffs.';
        output('Direct rejection limit','Direct · E25',fmt(r.keep,12,'down'),'× H(x)',[
          ['Proposed R',proposed==null?'Unspecified':String(proposed)],['Lower limit',fmt(t.lower,10,'up')],['E21 supply',fmt(r.amount,12,'down')]],note);
        break;
      }
      const below=r.keep.mul(s.m).cmp(r.cap)<=0;
      const checkTrial=TwinTargets.assess(r,false,s.assume?.r);
      const invalid=checkTrial.precisionLimited?'This trial falls inside the rounding interval. More precision is needed.':checkTrial.issues.includes('zero')?'R must be positive. The start 13 contributes a rejection.':checkTrial.issues.includes('pool')?'The retained floor is above what E21 supplies.':checkTrial.issues.includes('noInterval')?'No room at this multiplier. No positive R fits the lower and upper limits.':checkTrial.issues.includes('consistency')?'R must exceed '+fmt(checkTrial.lower,10)+' and fall below the displayed allowance.':null;
      output('Allowance at '+s.m+' times y',r.multiplier?'First positive allowance · '+r.multiplier+'×':'No positive allowance through 16×',fmt(r.head,6,'down'),'× H(y)',[
        ['Twin ceiling E20',fmt(r.cap,12,'up')],['Almost-prime floor E21',fmt(r.amount,10)],['After exclusions E22',fmt(r.keep,12,'down')]],
        (invalid?'<strong>'+invalid+'</strong>':below?'<strong>No room at this multiplier.</strong>':r.head.cmp(0)<=0?'<strong>Inconclusive at this multiplier.</strong>':s.assume?.r==null?'<b>A positive allowance.</b> Set a trial rejection bound to compare.':r.remaining.cmp(0)>0?'<b>Rejections fit the numerical limit.</b> The lower margin is '+fmt(r.remaining,6,'down')+' × H(y).':'<strong>The rejection bound exhausts this allowance.</strong>')+
        ' At Li’s product price the alternative E20 ceiling is '+fmt(r.alternateCap,15,'up')+'. It leaves '+fmt(r.alternateHead,12,'down')+' × H(y) with this E22. It uses the same pair saving but ignores edits to E20. The default calculation needs an extra distribution estimate at K. With a tighter restriction E23 retains '+fmt(r.narrow,14,'down')+'. The grouped product prices leave '+fmt(r.groupHead,15,'down')+' H(y) with the original signed estimate or '+fmt(r.signedHead,15,'down')+' H(y) with the stronger estimate. These tests require unproved distribution inputs.');
      break;
    }
    case 'brun':
      output('Brun’s constant','Upper endpoint','≤ '+fmt(r.sum,11,'up'),'',[
        ['Lower endpoint',fmt(r.lo,14,'down')],['Overlap removed',fmt(r.overlap,10)],['Uncovered sum',fmt(r.rates.E3,11,'up')]],
        '<b>Width '+sci(r.rates.E4.num())+'.</b> The new upper endpoint is the uncovered sum plus a tail of '+fmt(r.tail,10)+'. The overlap credit prevents the same reciprocal contributions from being charged twice.');
      break;
    case 'sizes':
      output('Proved in Lean · 50 marks','Through '+fmt(s.cut),'≥ '+fmt(r.fordSizes),'gap sizes',[
        [s.list<181?'If proved · 34 marks':'34 marks · conditional','≥ '+fmt(r.rates.E8)],['Under gap hypothesis',fmt(r.rates.I4)],['Multiple of '+fmt(6*s.scale)+' · proved','≤ '+fmt(r.provenSix)],['With estimate','≤ '+fmt(r.rates.E9)]],
        (s.list<181?'<strong>Unproved list length.</strong> ':'')+'A counterexample rules out 166 and below. The 50-mark proof gives <b>'+fmt(r.fordSizes)+'</b> sizes after arbitrarily long gaps. Ahmad’s bound gives '+fmt(r.formerSizes)+'. With the stronger 34-mark input, the seven-class cover gives '+fmt(r.certifiedSizes)+' sizes. Using the trial length alone gives '+fmt(r.trialSizes)+' if that selection holds. The separate I4 count assumes gaps through 154 eventually disappear.');
      break;
    case 'errors': {
      const cost=r.rates.I18, correction=s.v+Math.log(s.v/1024)-.25;
      output('Two-base error ceiling','Block j = '+s.j,'≈ '+bigSci(r.rates.I15),'candidates',[
        ['Old window cost',fmt(cost.mul(157))],['Disjoint cost',fmt(cost)],['Base 2 term s ≈',correction.toFixed(4)]],
        '<b>20.8× smaller coefficient.</b> This is the two-base bound for the restricted family. Counting disjoint windows separately saves a factor of 157. These reductions concern different quantities and cannot simply be multiplied.');
      break;
    }
  }
  $('chart').innerHTML=chart(r);
  if($('card').dataset.picked) showCard(picked,false);
}
const names={I20:'Small-prime filter',I21:'Smooth price',I13:'Sifted starts',I9:'Exclusions',E6:'Gap limit',E8:'Sizes',I4:'Conditional sizes',E7:'Lists',I10:'Pair weight',E17:'New margin',E16:'Original margin',E18:'Loss',I11:'Spacing',I12:'Auxiliary cost',I14:'Multiplier',E20:'Twin ceiling',E21:'Supply',E22:'Kept partners',E23:'Tighter cutoff',E25:'Conjecture',I19:'Copies',I6:'Labels',I7:'Short starts',I8:'Long starts',I5:'Classes',I15:'Two-base errors',I17:'Finite rate',I18:'Disjoint cost',I16:'Many bases',E24:'Power',E26:'Base 2',E28:'Growth',I2:'Six sizes',E9:'Multiple',E5:'Pair count',E1:'Lower',E4:'Width',E3:'Uncovered',E2:'Upper',E19:'Marked factors'};
const jump=id=>'<button class="rel" data-row="'+id+'"><code>'+id+'</code> '+(names[id]||rows[id].title)+'</button>';
const places=[17,18,19];
function showCensus(){
  const mode=$('cenDigits').value;
  const digits=mode?places.map(i=>Number($('sig'+i).value)):null;
  $('digitSliders').hidden=!mode;
  places.forEach((n,i)=>{$('ds'+n).textContent=(digits?.[i]??0)+' digits';});
  const out=$('cenResponse');
  const independent=$('cenIndependent');
  const extension=$('cenExtension').value;
  $('cenPairsWrap').hidden=extension!=='total';
  let r;
  try{r=Twin.census({extension,pairs:$('cenPairs').value,tailModel:$('cenTail').value,digits,a:$('cenA').value,b:$('cenB').value,ends:$('cenEnds').checked,four:$('cenFour').checked});}
  catch(e){out.textContent='';independent.textContent=e.message;return;}
  const line=(lab,cut,met,goal)=>'<div><div class="kicker">'+lab+'</div><b>'+goal+'</b><span>'+(cut.cmp(0)<0?'Fails even at zero':'Limit '+commas(String(cut)))+'</span><strong '+(met?'':'class="miss"')+'>'+(met?'Within limit':'Inconclusive')+'</strong></div>';
  independent.innerHTML='<p>The extra pairs add at least <b>'+r.credit.str(20,'down')+'</b>. The selected tail costs at most <b>'+r.price.str(18,'up')+'</b>.</p>'+
    '<div class="cenResults">'+
    line('E1 · Without positions',r.noPositionCut,r.beatsLow,'B ≥ '+r.blockLower.str(17,'down'))+
    line('E2 · Without positions',r.newUpperCut,r.beatsHigh,'B ≤ '+r.blockUpper.str(17,'up'))+'</div>'+
    '<p>Each limit is the largest weighted discrepancy that still gives B &gt; 1.84180169704896 or B &lt; 2.0760116452, respectively. Multiply the first discrepancy by ten and add the second.</p>'+
    (r.exactLower===null?'<p>Set both discrepancies to zero and select 20 blocks and full precision to see the effect of including the sums of positions.</p>':
    '<p><b>If the original counts and position sums are exact</b>, the same assumptions give '+r.exactLower.str(17,'down')+' ≤ B ≤ '+r.exactUpper.str(17,'up')+'.</p>');
  out.innerHTML='<p>Ten times the first discrepancy plus the second gives <b>'+commas(String(r.weighted))+'</b>. Each test passes up to its own limit.</p>'+
    (digits?'<p>Keeping <b>'+digits.reduce((a,b)=>a+b,0)+' of 99 digits</b>. '+(mode==='9,11,10'&&!r.four?'Enable the four-level model to try its lower test. ':'')+
      (r.fullHigh===null?'The tightest upper test requires exact block counts. To try it, enter zero in both boxes.':'')+'</p>':'')+
    '<div class="cenResults">'+
    line('E1 · Lower',r.lowerCut,r.passes.E1,'B &gt; 1.84180169704896')+
    line('E2 · Upper',r.upperCut,r.passes.E2,'B &lt; 2.0760116452')+
    line('E2 · Stronger',r.tighterCut,r.passes.strongerE2,'B &lt; 2.07601164223')+
    (r.fullHigh===null?'':line('E2 · Exact counts',Twin.q(0),r.passes.positionE2,'B &lt; 2.07601163765'))+'</div>';
}
function resetCensus(){
  $('cenDigits').value='';$('cenExtension').value='blocks';$('cenTail').value='product';$('cenPairs').value='41389777370';
  places.forEach((n,i)=>{$('sig'+n).value=i?'12':'10';});
  $('cenA').value='0';$('cenB').value='2850';
  $('cenEnds').checked=$('cenFour').checked=false;
  showCensus();
}
$('cenReset').onclick=resetCensus;
$('cenDigits').onchange=()=>{
  const v=$('cenDigits').value;
  if(v&&v!=='other')v.split(',').forEach((n,i)=>{$('sig'+places[i]).value=n;});
  showCensus();
};
places.forEach(n=>$('sig'+n).oninput=()=>{$('cenDigits').value='other';showCensus();});
for(const id of ['cenA','cenB','cenEnds','cenFour','cenExtension','cenPairs','cenTail'])$(id).addEventListener('input',showCensus);
showCensus();
function openTab(id) {
  $('census').hidden=id!=='brun';
  active=id;
  const t=tabs[id],all=id==='all';
  $('overview').hidden=!all;
  for(const e of document.querySelectorAll('.desk,.trace,#directory'))e.hidden=all;
  $('mapLink').href=all?'#allBounds':'#directory';
  $('tabs').innerHTML='<button data-tab="all" aria-pressed="'+all+'">All values &amp; targets</button>'+Object.entries(tabs).map(([k,v])=>'<button data-tab="'+k+'" aria-pressed="'+(active===k)+'">'+v[0]+'</button>').join('');
  if(all){calculate();return;}
  $('heading').textContent=t[1];$('question').textContent=t[2];
  $('controls').innerHTML=t[3].map(k=>{
    const [title,a,b,step]=axes[k];
    return '<div class="knob"><div class="sliderhead"><label for="in-'+k+'">'+title+'</label><output id="out-'+k+'" for="in-'+k+'"></output></div><input type="range" data-key="'+k+'" id="in-'+k+'" min="'+a+'" max="'+b+'" step="'+step+'"></div>';
  }).join('');
  $('presets').innerHTML=t[4].map(([text],i)=>'<button data-preset="'+i+'">'+text+'</button>').join('');
  if(id==='partners'&&sheet.direct){
    for(const k of ['m','loss'])$('in-'+k).closest('.knob').hidden=true;
    $('presets').innerHTML='<button data-tab="all">Edit direct pins</button>';
    $('heading').textContent='How many rejections can the direct test afford?';
    $('question').textContent='Use the retained candidates through x and their rejection ceiling on the same scale.';
  }
  $('scope').textContent=id==='partners'&&sheet.direct?'The direct test compares R and E22 through x. Window pins are held separately.':t[5];$('trail').innerHTML='<span class="label">Related rows</span>'+t[6].map(jump).join('');
  $('math').innerHTML='<div class="eq">'+t[8]+'</div>'+t[9]; $('detail').open=false;
  if(id==='partners'&&sheet.direct)$('math').innerHTML='<div class="eq">0 &lt; R &lt; E22</div>Both counts are divided by H(x). E20 can impose an additional lower restriction through E21. No multiplier is used.';
  picked=id==='partners'&&sheet.direct?'E22':t[7];
  calculate();listRows();showCard(picked,false); const el=$('rows').querySelector('[aria-current=true]');if(el)$('rows').scrollTop=el.offsetTop-$('rows').firstElementChild.offsetTop;
}
const inverse={feeds:'uses',uses:'feeds',conditional:'requires',shares:'shares'};
const relationNames={feeds:'Feeds',uses:'Uses',conditional:'May help',requires:'Could use',shares:'Shared argument'};
const links={};
for(const r of Object.values(rows)) links[r.id]=new Map(r.links.map(([k,id])=>[id,k]));
for(const r of Object.values(rows))for(const [type,id] of r.links)if(!links[id].has(r.id))links[id].set(r.id,inverse[type]);
const experiments={E11:'sizes',E12:'sizes',E13:'sizes',E14:'sizes',E15:'sizes',E10:'sizes',E6:'scores',I1:'wheel',I3:'labels',E27:'errors'};
for(const [k,v] of Object.entries(tabs))for(const id of v[6])experiments[id]??=k;
function showCard(id,focus) {
  picked=id; const r=rows[id],p=$('card'),context=TwinScenario.context(id,last);
  const group=Array.from(links[id].entries());
  const main=experiments[id];
  const lines=Object.entries(relationNames).map(([type,label])=>{
    const target=group.filter(([i,k])=>k===type).map(([i])=>jump(i)).join('');
    return target?'<div class="line"><b>'+label+'</b> '+target+'</div>':'';
  }).join('');
  p.dataset.picked=id;
  const cur=last.rates[id];
  const showChange=Object.hasOwn(last.rates,id);
  p.innerHTML='<div class="kicker"><code>'+id+'</code> '+(id[0]==='E'?'External benchmark':'Internal calculation')+'</div><h3>'+context.title+'</h3><div class="val">'+(showChange?sheet.valueFor(id,last):r.value)+'</div><p>'+context.about+'</p><p><b>Scope</b> · '+context.assumptions+'</p>'+
    (showChange?'<p>Paper · '+r.title+' · '+r.value+'</p>':'')+
    lines+'<p style="font-size:13px;margin:12px 0">“May help” and “Could use” require another estimate. Shared arguments do not transfer numbers automatically.</p>'+
    (main?'<button class="jump" data-open="'+main+'">Explore '+tabs[main][0].toLowerCase()+' ↑</button>':'')+
    '<div class="src"><a target="_blank" rel="noopener" href="'+base+r.proof+'.lean">'+r.proof.split('/').at(-1)+'.lean ↗</a>'+r.reference.map((l,i)=>'<a target="_blank" rel="noopener" href="'+l+'">'+(['E7','E8','E9','E24'].includes(id)?'Prior comparison ':'Reference ')+(i+1)+' ↗</a>').join('')+'</div>';
  for(const node of $('rows').children)node.setAttribute('aria-current',String(node.dataset.item===id));
  if(focus){
    const el=$('rows').querySelector('[aria-current="true"]');
    if(el)$('rows').scrollTop=el.offsetTop-$('rows').firstElementChild.offsetTop;
    if(window.innerWidth<=760)p.scrollIntoView({block:'nearest'});
  }
}
function listRows() {
  const term=$('query').value.trim().toLowerCase();
  $('filter').innerHTML=['All','External','Internal'].map(n=>'<button data-filter="'+n+'" aria-pressed="'+(n===filter)+'">'+n+'</button>').join('');
  const set=Object.values(rows).filter(r=>(filter==='All'||filter[0]===r.id[0])&&(!term||[r.id,r.title,r.value,r.about,r.proof].join(' ').toLowerCase().includes(term)));
  $('rows').innerHTML=set.map(r=>'<button class="entry" data-item="'+r.id+'" aria-current="'+(r.id===picked)+'"><code>'+r.id+'</code><span>'+r.title+'</span><span class="value">'+r.value+'</span></button>').join('')||'<p>No matches. Try a row number or a shorter search.</p>';
}
if(location.protocol==='file:'){
  for (const a of document.querySelectorAll('nav a')) if(a.href.endsWith('.pdf'))a.href='../'+a.href.split('/').pop();
}
const baseline=run();
const sheet=TwinWorksheet({axes,state,tabs,rows,baseline,links,relationNames,base,fmt,bigSci,calculate,openTab});
$('controls').addEventListener('input',e=>{if(e.target.dataset.key){sheet.change(e.target.dataset.key,+e.target.value);calculate();}});
$('reset').onclick=()=>{sheet.reset();resetCensus();openTab(active);};
$('query').oninput=()=>{listRows();const el=$('rows').querySelector('[data-item]');if(el)showCard(el.dataset.item,false);};
document.addEventListener('click',e=>{
  if(e.target.closest('a[href="#moments"],a[href="#momentQuartic"]')&&active!=='all')openTab('all');
  const b=e.target.closest('button');if(!b)return;
  const d=b.dataset;
  if(d.tab)openTab(d.tab);
  if(d.preset!==undefined){for(const [k,v] of Object.entries(tabs[active][4][+d.preset][1]))sheet.change(k,v);calculate();}
  if(d.filter){filter=d.filter;listRows();const el=$('rows').querySelector('[data-item]');if(el)showCard(el.dataset.item,false);}
  if(d.item)showCard(d.item,innerWidth<=760);
  if(d.row){filter='All';$('query').value='';listRows();showCard(d.row,true);(innerWidth>760?$('directory'):$('card')).scrollIntoView({block:'start'});}
  if(d.open){openTab(d.open);$('tabs').scrollIntoView({block:'start'});}
});
$('meta').innerHTML=verified.modules+' Lean modules · '+commas(String(verified.theorems))+' theorems<br>'+Object.keys(TWIN_DATA.expressions).length+' exported expressions · <a href="'+base+'calculator/Export.lean" target="_blank" rel="noopener">View exporter ↗</a>';
let schedule;
window.addEventListener('resize',()=>{clearTimeout(schedule);schedule=setTimeout(()=>{if(active!=='all')$('chart').innerHTML=chart(last);},50);});
openTab('all');
})();
