(() => {
'use strict';
const {q,F,inputs}=Twin;
const {solve,read,fee}=TwinTargets;
const $=id=>document.getElementById(id);
const escape=s=>String(s).replaceAll('&','&amp;').replaceAll('<','&lt;').replaceAll('>','&gt;').replaceAll('"','&quot;');
const own=(o,k)=>Object.hasOwn(o,k);
const digits=s=>s.replace(/(\.\d*?)0+$/,'$1').replace(/\.$/,'');
const exact=x=>{
  const v=q(x);
  if(TwinTargets.spelling(v)!==String(v))return TwinTargets.spelling(v);
  for(const k of [0,5,9,10,12,16,20])if(!v.round(k).cmp(v))return digits(v.str(k)).replace('−','-');
  return String(v);
};
function num(x,k=10) {
  const v=q(x);
  if(v.n===0n)return '0';
  if(v.n<0n)return '−'+num(v.mul(-1),k);
  if(v.cmp('0.000000001')<0||v.cmp(1e10)>=0) {
    const {mantissa,power}=v.scientific();
    return num(mantissa,4)+' × 10<sup>'+power+'</sup>';
  }
  return digits(v.str(k,'down'))+(v.round(k,'down').cmp(v)?'…':'');
}
function mark(x,k=10) {
  return '<span class="number" title="'+escape(q(x))+'">'+num(x,k)+'</span>';
}
function span(s,k=10) {
  if(!s)return 'No value';
  if(!s.hi)return (s.left?'&gt; ':'≥ ')+mark(s.lo,k);
  if(!s.lo.cmp(s.hi))return mark(s.lo,k);
  if(!s.lo.n&&!s.left)return (s.right?'&lt; ':'≤ ')+mark(s.hi,k);
  return (s.left?'(':'[')+mark(s.lo,k)+', '+mark(s.hi,k)+(s.right?')':']');
}
function scales(list) {
  const groups=[];
  for(const n of list) {
    if(groups.length&&n===groups.at(-1)[1]+1)groups.at(-1)[1]=n;
    else groups.push([n,n]);
  }
  return groups.map(([a,b])=>a===b?a+'×':a+'–'+b+'×').join(' or ');
}
const quantities={
  m:['m','Window multiplier','Compare the counts up to y and up to m times y, with m an integer from 2 through 16.'],
  a:['E20','Twin count ceiling','An upper limit for the number of twins divided by the forecast.'],
  l:['E21','Candidate supply','A lower bound on the number of primes p for which p + 2 has at most two prime factors, in forecast units.'],
  c:['E22','Retained candidates','A lower bound on the part of E21 kept by the factor restriction.'],
  r:['R','Rejection bound','A proposed upper bound on how many of the retained partners fail either test. No such estimate is supplied by the calculator.']
};
const icon=locked=>'<svg width="16" height="16" viewBox="0 0 24 24" aria-hidden="true" fill="none" stroke="currentColor" stroke-width="1.9" stroke-linecap="round" stroke-linejoin="round"><rect x="4.5" y="10" width="15" height="11" rx="2.2"/><path d="'+(locked?'M8 10V7a4 4 0 1 1 8 0v3':'M8 10V7a4 4 0 0 1 8-1')+'M12 14v3"/></svg>';
const clusters=[
  ['partners','Candidates for twins','Window inputs and counting estimates',['credits','credit3','ceilingShift','m','loss'],['E19','E20','E21','E22','E23','I14','E25']],
  ['errors','Testing the partners','I15 bounds composites that pass',['j','errors','debit','v'],['I15','E24','I16','I17','I18','E26','E27','E28']],
  ['scores','Weights for a gap of 154','Separate gap test',['scoreChange','weightChange'],['E6','E16','E17','E18','I10','I12','I21']],
  ['wheel','Small-prime sieve','Feeds the gap test',['exp','stages','price'],['I1','I3','I11','I13','I20']],
  ['labels','Repeated labels','Synthetic counts',['k','pcap','tcap','twins'],['I5','I6','I19','I7','I8','I9']],
  ['sizes','Recurring gap sizes','Distinct sizes',['cut','list','bulk','scale'],['E7','E8','E9','I2','I4']],
  ['brun','Brun’s constant','Reciprocal sum',['width','overlap','tail'],['E5','E1','E4','E3','E2']],
  ['special','Special gaps','Published bounds',[],['E10','E11','E12','E13','E14','E15']]
];
const ids=clusters.flatMap(c=>c[4]);
const impacts={
  E19:'One input to the candidate calculation. The worksheet has no scalar substitution for this distribution estimate.',
  E20:'In the window test the allowance drops by exactly the increase in this ceiling. In the direct test the ceiling only checks consistency.',
  E21:'The E22 floor can use this supply after the factor exclusion charge.',
  E22:'Each extra forecast unit raises the direct limit by one unit. In the window test the gain is m.',
  E23:'This narrower group is a second output of E21. The current test uses the E22 group.',
  E24:'Slower growth than the forecast lets the explicit error in I15 fit any fixed positive margin.',
  E25:'The target stays open until the required estimates are proved on arbitrarily large cutoffs.',
  I14:'First multiplier with positive certified room before any rejection cost. The selected multiplier is a separate input.',
  I15:'Lean verifies that this error fits any fixed positive share of the forecast at sufficiently large cutoffs.',
  I16:'Switching to more bases also changes the rejection count. The joint target uses exactly bases 2 and 3.'
};
globalThis.TwinWorksheet=function({axes,state,tabs,rows,baseline,links,relationNames,base,fmt,bigSci,calculate,openTab}) {
  let direct=false,pins={},error={},directR,windowR,invalidLink=false,changedOnly=false,solution=null,previous='',current;
  const planner=TwinPlanner(calculate);
  const fields=Object.keys(quantities);
  const groups=$('catalog');
  const basename=key=>quantities[key][1];
  const blocked=k=>(direct&&(k==='m'||k==='loss'))||(k==='credits'||k==='credit3')&&own(pins,'l')||k==='ceilingShift'&&own(pins,'a');
  const hasPins=()=>Object.keys(pins).length>0||Object.keys(error).length>0||windowR!=null||directR!=null;
  const view=()=>({...state,m:pins.m??state.m,assume:{...pins,r:direct?windowR:pins.r}});
  const auto=TwinAutoUI(()=>{
    const args=TwinScenario.encode(direct,pins,state,{research:planner.values(),second:planner.second(),third:planner.third()});
    const o=JSON.parse(decodeURIComponent(args.slice(7)));
    delete o.window;delete o.directR;
    if(o.research){o.bounds=o.research;delete o.research;}
    return o;
  },patch=>{Object.assign(state,patch);calculate();});
  function slider(k) {
    const [title,a,b,step]=axes[k];
    return `<div class="barControl"><div><label for="sheet-${k}">${title}</label><output for="sheet-${k}" id="live-${k}"></output></div><input type="range" id="sheet-${k}" data-slide="${k}" min="${a}" max="${b}" step="${step}"></div>`;
  }
  function buildRow(id){
    const r=rows[id];
    const relations=Array.from(links[id],([other,type])=>'<button data-seek="'+other+'">'+relationNames[type]+' <code>'+other+'</code></button>').join('');
    return `<details class="bound" id="bound-${id}" data-bound="${id}">
      <summary><code>${id}</code><span class="boundTitle" id="name-${id}">${r.title}</span><span class="readings"><b id="value-${id}"></b><small id="delta-${id}"></small></span><span class="caret">⌄</span></summary>
      <div class="boundBody"><p><b>Paper</b> &nbsp;${r.value}</p><p><span id="scope-note-${id}">${TwinScenario.context(id).about}</span></p><p><b>Scope</b> &nbsp;${TwinScenario.context(id).assumptions}</p><p>${impacts[id]||'This row has no numerical requirement in the current twin-prime test.'}</p>
      <div class="relations">${relations}</div><div class="proofLinks"><a target="_blank" rel="noopener" href="${base+r.proof}.lean">${r.proof.split('/').at(-1)}.lean ↗</a>${r.reference.map((link,i)=>'<a target="_blank" rel="noopener" href="'+link+'">'+(['E7','E8','E9','E24'].includes(id)?'Prior comparison ':'Reference ')+(i+1)+' ↗</a>').join('')}</div></div>
    </details>`;
  }
  groups.innerHTML=clusters.map(([id,title,tag,controls,members])=>`<article class="cluster" id="group-${id}">
    <div class="clusterHead"><h3>${title}</h3>${tabs[id]?'<button data-open="'+id+'">Chart ↗</button>':''}</div>
    <small class="clusterTag">${tag}</small>
    ${controls.length?'<div class="barControls">'+controls.map(slider).join('')+'</div>':''}
    <div class="clusterResult" id="summary-${id}"></div>
    <div>${members.map(buildRow).join('')}</div>
  </article>`).join('');
  $('pinRows').innerHTML=fields.map(k=>{
    const [code,name,desc]=quantities[k];
    return `<div class="pinRow" id="pinrow-${k}"><label for="trial-${k}" title="${desc}"><code>${code}</code><span>${name}</span></label>
      <div class="pinInput"><input type="text" autocomplete="off" aria-describedby="goalQuestion" spellcheck="false" inputmode="${k==='m'?'numeric':'decimal'}" maxlength="2049" data-trial="${k}" id="trial-${k}" placeholder="Unknown">
        <button aria-pressed="false" data-pin="${k}" id="pin-${k}">${icon(false)}</button></div>
      <div class="joint" id="target-${k}"></div></div>`;
  }).join('');
  const baselineDisplay=(k,r)=>({a:r.cap,l:r.amount,c:r.keep,m:r.s.m,r:null})[k];
  const fixedValue=k=>pins[k]!=null?pins[k]:baselineDisplay(k,current);
  const routes=['prime','both'].map(name=>Twin.paperRoute(name));
  $('routeOptions').innerHTML=routes.map((v,i)=>
    '<button type="button" data-paper="'+v.mode+'" aria-pressed="false">'+
    '<b>'+(i?'Both deductions':'Prime neighbors only')+'</b><span>E21 &nbsp;'+exact(v.l)+'</span>'+
    '<span>E22 &nbsp;'+exact(v.c)+'</span><span>E23 &nbsp;'+exact(v.narrow)+'</span>'+
    '<span>Shortfall at 9× &nbsp;'+exact(v.gap9)+'</span><em>Use these estimates</em></button>'
  ).join('');
  const routeNote=$('routeInfo').textContent;
  function reflectRoute(r,invalid) {
    let matched=false;
    for (const v of routes) {
      const active=!invalid&&own(pins,'a')&&own(pins,'l')&&!own(pins,'c')&&
        !v.a.cmp(r.cap)&&!v.l.cmp(r.amount);
      const b=document.querySelector('[data-paper="'+v.mode+'"]');
      b.setAttribute('aria-pressed',String(active));
      b.querySelector('em').textContent=active?'Applied to worksheet ✓':'Use these estimates';
      if(active)matched=v;
    }
    $('routeInfo').textContent=matched?
      'E20 is pinned to '+exact(matched.a)+'. E21 is pinned to '+exact(matched.l)+
      '. At 9× the test still falls short by '+exact(matched.gap9)+' before rejections. Release the pins to return to the slider estimates.':routeNote;
  }
  function setPin(k,x) {
    invalidLink=false;
    const message=$('trial-'+k);
    try {
      const v=read(k,x);
      pins[k]=v;
      delete error[k];message.removeAttribute('aria-invalid');
    }catch(e) {error[k]=e.message;message.setAttribute('aria-invalid','true');}
  }
  function drop(k) {
    delete pins[k];delete error[k];
    $('trial-'+k).removeAttribute('aria-invalid');
    if(k==='r'&&!direct)state.loss=0;
  }
  function clear(){
    for(const k of fields)drop(k);
    directR=windowR=undefined;state.loss=0;invalidLink=false;
    pins={};error={};
  }
  function reset(){
    planner.set();clear();direct=false;Object.assign(state,inputs);
    changedOnly=false;$('findBound').value='';
    if(location.hash.startsWith('#trial='))history.replaceState(null,'',location.pathname+location.search);
  }
  function chooseMethod(isDirect){
    if(direct===isDirect)return;
    if(direct)directR=pins.r;else windowR=pins.r;
    delete pins.r;delete error.r;$('trial-r').removeAttribute('aria-invalid');
    direct=isDirect;
    if((direct?directR:windowR)!=null)pins.r=direct?directR:windowR;
  }
  function change(k,n){
    if(blocked(k))return;
    if(k==='m') {
      if(own(pins,k))setPin(k,n);
      else state.m=n;
    } else if(k==='loss'){
      if(direct)windowR=q(n).div(1000);else setPin('r',q(n).div(1000));
    } else state[k]=n;
  }
  function updateSlider(slider,k,out,r){
    const raw=k==='loss'&&r.s.assume?.r!=null?r.trialLoss.mul(1000).num():r.s[k];
    const [,lo,hi,,format]=axes[k],n=Math.max(lo,Math.min(hi,raw));
    slider.value=n;
    slider.style.setProperty('--fill',(100*(n-lo)/(hi-lo))+'%');
    slider.disabled=blocked(k);
    const note=slider.disabled?(k==='m'||k==='loss'?'Window only':k==='ceilingShift'?'E20 pinned':'E21 pinned'):
      k==='loss'?(r.s.assume?.r==null?'Unspecified':num(r.trialLoss,5).replace('<sup>','^').replace('</sup>','')):format(raw);
    if(k==='loss'&&raw>hi)slider.disabled=true;
    out.textContent=note;slider.setAttribute('aria-valuetext',note);
  }
  function activeFields() {return fields.filter(k=>!direct||k!=='m');}
  function paintPins(r,z,invalid) {
    const fixed=activeFields().filter(k=>own(pins,k));
    for(const k of fields){
      const held=own(pins,k),v=fixedValue(k);
      const row=$('pinrow-'+k),input=$('trial-'+k),lock=$('pin-'+k);
      row.hidden=direct&&k==='m';
      row.classList.toggle('held',held&&!error[k]);
      if(document.activeElement!==input&&!error[k])input.value=v==null?'':exact(v);
      lock.setAttribute('aria-pressed',String(held));
      lock.setAttribute('aria-label',(held?'Release ':'Pin ')+basename(k).toLowerCase());
      lock.title=held?'Release this value':k==='r'?'Pin the proposed rejection bound':'Hold this value fixed';
      lock.innerHTML=icon(held);
      lock.disabled=!held&&v==null&&(!z?.ok||invalid);
      const dst=$('target-'+k);
      const diff=z?.ok&&v!=null&&q(v).cmp(z.value[k]);
      dst.classList.toggle('proposed',!!diff||k==='r'&&!held);
      dst.innerHTML=invalid||!z?.ok?'—':(held?'<small>Fixed</small> ':'')+mark(z.value[k],12)+(k==='m'?'×':'');
    }
    const err=Object.entries(error).filter(([k])=>!direct||k!=='m');
    $('inputError').hidden=!err.length&&!invalidLink;
    $('inputError').textContent=invalidLink?'Invalid shared link. The controls show the previous valid calculation.':err.map(([k,msg])=>basename(k)+'. '+msg).join(' ');
    $('lockCount').textContent=fixed.length?'· '+fixed.length+' fixed':'· all free';
    $('useTarget').disabled=invalid||!z?.ok||fixed.length===activeFields().length;
    $('unpin').disabled=!hasPins();
    $('resetSheet').disabled=!Object.keys(planner.values()).length&&!planner.second()&&!planner.third()&&!planner.bad&&!invalidLink&&!hasPins()&&!direct&&Object.keys(inputs).every(k=>state[k]===inputs[k])&&!changedOnly&&!$('findBound').value;
    $('copyTrial').disabled=invalid||planner.bad||invalidLink;
    $('example').textContent=direct?'Try R = 0.36':'Try R = 0.40';
    $('goalQuestion').innerHTML=direct?'Count primes <i>p</i> up to <i>x</i>. How many partners <i>p</i> + 2 can fail the tests while still forcing infinitely many twins?':
      'For arbitrarily large cutoffs <i>y</i>, look for a prime <i>p</i> between <i>y</i> and <i>my</i> with <i>p</i> + 2 also prime.';
    for(const b of document.querySelectorAll('[data-method]'))b.setAttribute('aria-pressed',String((b.dataset.method==='direct')===direct));
  }

  function chartBudget(r,z) {
    if(direct){
      const v=pins.r??z?.value?.r, ceiling=r.keep;
      if(v==null||ceiling.cmp(0)<=0)return '';
      const larger=ceiling.max(v),w=x=>Math.max(0,100*x.div(larger).num()).toFixed(2);
      return `<div class="pairBars">
        <div>Candidate floor <b>${mark(ceiling)}</b></div><i style="width:${w(ceiling)}%"></i>
        <div>${own(pins,'r')?'Pinned':'Example'} rejections <b>${mark(v)}</b></div><i class="compare" style="width:${w(v)}%"></i>
        </div>`;
    }
    const amounts=TwinTargets.multipliers.map(m=>F.headroom(m,r.cap,r.keep).sub(pins.r??0));
    const max=amounts.reduce((a,x)=>a.max(x).max(x.mul(-1)),q('0.00000000000001'));
    return '<div class="microCaption"><span>'+(own(pins,'r')?'Margin after rejections':'Room for rejections')+'</span><span>Click a multiplier</span></div><div class="miniGraph">'+amounts.map((x,i)=>{
      const m=i+2,pos=x.n>0n,height=x.n?Math.max(2,Math.abs(x.div(max).num())*45):0;
      return `<button data-scale="${m}" aria-label="Pin multiplier ${m}, margin ${digits(x.str(9))}" aria-pressed="${m===r.s.m}" title="${m}× · ${digits(x.str(12))} forecast units"><span class="column"><i class="${pos?'pos':'neg'}" style="height:${height}%"></i></span>${m}</button>`;
    }).join('')+'</div>';
  }
  function evaluateTrial(r,z,invalid){
    const card=$('forecast'),desc=$('diagnosis'),head=$('verdict'),metric=$('metricLabel'),note=$('whyOpen');
    const alpha=direct?1:r.s.m,ceiling=direct?r.keep:r.head;
    const unit=direct?'H(x)':'H(y)',origin=direct?'x':alpha+'y';
    if(invalid) {
      card.dataset.state='bad';head.textContent='Check the input';desc.textContent='The targets are paused until the invalid field is fixed.';
      $('budgetPlot').innerHTML='';note.textContent='The worksheet below keeps the last valid calculation.';metric.textContent='Input needed';
      return;
    }
    const trial=TwinTargets.assess(r,direct,pins.r);
    const fixed=own(pins,'r');
    const badPool=trial.failures.includes('pool'),badLo=fixed&&trial.failures.includes('consistency');
    const goal=ceiling.cmp(0)>0;
    const limited=z.precisionLimited||trial.precisionLimited;
    const valid=z.ok&&trial.fits;
    card.dataset.state=limited?'change':!z.ok?'bad':valid?'ok':'change';
    card.dataset.comparison=trial.below?'below':'above';
    metric.textContent=direct?'Direct test · rejections':'Window test · '+alpha+'× trial';
    head.innerHTML=limited?'At the precision limit':!z.ok?'Pins conflict':!goal?'No room here':badPool?'Supply too low':trial.lower.cmp(ceiling)>=0?'No admissible R':'<span class="limit">'+mark(trial.lower,10)+' &lt; R &lt; '+mark(ceiling,10)+'</span><small>Rejections through '+origin+' divided by '+unit+'</small>';
    let line='';
    if(limited)line='This input lies inside the certified rounding interval. The solver cannot tell whether it fits.';
    else if(badPool)line='E21 cannot support this E22 at the paper’s exclusion cost. The supply would need to reach at least '+mark(r.keep.add(fee),12)+'.';
    else if(fixed&&!q(pins.r).n)line='R must be positive. The start 13 is already counted. Its partner 15 passes the size filter and fails the base-2 test.';
    else if(badLo||trial.lower.cmp(ceiling)>=0&&goal)line='E21 and E20 force R above '+mark(trial.lower,12)+', even if you pin a weaker E22. '+(badLo?'The pinned R is too small.':'That leaves no admissible rejection bound.');
    else if(!goal)line='Even before rejections, the available margin is '+mark(ceiling)+' '+unit+'. A positive margin is required.';
    else if(fixed){
      const dir=trial.slack.cmp(0);
      line=dir>0?'The pinned rejection bound leaves a margin of '+mark(trial.slack)+' '+unit+'.':
        dir===0?'The bound is exactly at the cutoff. Equality leaves no margin.':'Your rejection bound is too high by '+mark(trial.slack.mul(-1))+' '+unit+'. Equality would still fall short.';
    }else line='R bounds the number of retained partners that fail the base 2 or 3 Fermat test, measured in units of the twin prime forecast '+unit+'.';
    if(z.ok){
      const changes=activeFields().filter(k=>k!=='r'&&q(baselineDisplay(k,r)).cmp(z.value[k])!==0);
      if(changes.length)line+=' <b>One option is to change '+changes.map(k=>quantities[k][0]+' to '+mark(z.value[k],10)+(k==='m'?'×':'')).join(' and ')+'.</b>';
      else if(fixed&&trial.fits)line+=' <b>The arithmetic fits.</b>';
    }else if(!limited){
      line+='<div class="fixes"><span>Release</span>'+z.releases.map(ks=>'<button data-release="'+ks.join(',')+'">'+ks.map(k=>quantities[k][0]).join(' + ')+'</button>').join('<span>or</span>')+'</div>';
    }
    if(!direct){
      const endpoint=TwinSurface.rejection(r,alpha,pins.r);
      const simple=endpoint.fits==null?'The rounding interval is too wide to decide.':
        endpoint.fits&&fixed?'This trial meets the infinitude test conditionally.':
        endpoint.fits?'An estimate on actual rejections is still needed.':'The current inputs fail the infinitude check.';
      line+='<div class="allScales"><b>Only asking for infinitely many pairs?</b> The rejection limit is R &lt; '+mark(endpoint.limit,12)+' H(y) at this scale. '+simple+' <a href="https://github.com/mingusb/twin-primes/blob/main/calculator/JointReach.lean" target="_blank" rel="noopener">Lean proof ↗</a></div>';
    }
    desc.innerHTML=line;
    $('budgetPlot').innerHTML=chartBudget(r,z);
    note.innerHTML='<b>Unproved estimate</b> &nbsp;The prime pattern <i>q</i>, 3<i>q</i> − 2 alone would force R ≥ '+mark(trial.predicted,6)+' under the <a href="https://arxiv.org/pdf/math/0606088#page=5" target="_blank" rel="noopener">Hardy–Littlewood conjecture</a>. '+(trial.below?'This conflicts with the trial.':'This one family fits the trial.')+' A proof must control all rejections at arbitrarily large cutoffs.';
  }
  function ranges(z,invalid){
    if(invalid||!z?.ok)return '<p>'+(invalid?'Correct the highlighted input.':'No simultaneous solution under these pins. Release one of the combinations above to see ranges.')+'</p>';
    let out='<p>Each range is for one quantity. In the middle column the other free values can adjust. The last column holds the other values in the example set fixed. Picking independently from the middle column can fail.</p>';
    out+='<div class="bandRow bandHeading"><span>Quantity</span><span>With your pins</span><span>Other targets fixed</span></div>';
    for(const k of activeFields()) {
      const ownRange=own(pins,k)?'Fixed at '+mark(pins[k],12):k==='m'?scales(z.scales):z.spans[k].map(s=>span(s,12)).join(' or ');
      out+='<div class="bandRow"><b>'+quantities[k][0]+' · '+basename(k)+'</b><span>'+ownRange+'</span><span>'+(k==='m'?scales(z.local.m):span(z.local[k],12))+'</span></div>';
    }
    out+='<p>A square bracket includes its endpoint. A round bracket excludes it. A trailing … marks a truncated number. Hover over an endpoint for the exact fraction.</p>';
    out+='<details class="fractions"><summary>Exact rational endpoints</summary>';
    for(const k of activeFields().filter(k=>k!=='m')){
      const frac=t=>(t.left?'(':'[')+String(t.lo)+', '+(t.hi==null?'∞':String(t.hi))+(t.right||!t.hi?')':']');
      out+='<p><b>'+quantities[k][0]+'</b> · '+z.spans[k].map(frac).join(' ∪ ')+' &nbsp; / &nbsp; '+frac(z.local[k])+'</p>';
    }
    return out+'</details>';
  }
  function reasoning(){
    const link=(f,label)=>'<a target="_blank" rel="noopener" href="'+base+f+'.lean">'+label+' ↗</a>';
    return `<p>A twin prime pair consists of two primes like 11 and 13. Start with each prime <i>p</i> through <i>x</i> and test its proposed partner <i>p</i> + 2. E21 counts candidates whose partner has at most two prime factors. E22 keeps partners of the form <i>u q</i>, with <i>q</i> prime, <i>u</i> either 1 or prime and <i>u</i>⁴ ≤ <i>q</i>³. This keeps every twin pair.</p>
      <p>We test whether the partner passes the Fermat checks at bases 2 and 3. Every retained candidate is a rejection, a composite that passes, or a real twin. Subtracting both kinds of loss leaves the twin count.</p>
      <p class="formula">Twins = retained candidates − rejections − false passes</p>
      <p>We measure counts against the Hardy–Littlewood forecast <i>H</i>(<i>x</i>) ≈ 1.32032 <i>x</i> / log² <i>x</i>. This sets the unit. It assumes no prediction about how many twins exist. E20 is an upper limit on the twin count in those units. E21 and E22 are lower bounds used at sufficiently large cutoffs.</p>
      ${direct?'<p>For the <strong>direct</strong> test, propose an upper bound R on rejections through <i>x</i> divided by H(x). A fixed positive difference from E22 forces the twin count to grow without bound along an unbounded sequence of cutoffs. No E20 estimate is needed for this implication.</p><p class="formula">R &lt; E22</p>':
      '<p>For the <strong>window</strong> test, set <i>x</i> = <i>my</i> and measure rejections through <i>x</i> in units of H(y). To find a twin beyond <i>y</i>, the surviving count through <i>x</i> must exceed the entire twin count through <i>y</i>. For every fixed integer <i>m</i> ≥ 2, the ratio H(my)/H(y) tends to <i>m</i>. The slider explores the first fifteen choices.</p><p class="formula">R &lt; m E22 − E20</p>'}
      <p>The I15 bound on composite partners that pass the tests becomes negligible compared with H. The strict inequality leaves room for that positive error. A proof of the proposed R bound along an unbounded sequence is missing.</p>
      <p>Let D be the paper’s exclusion charge, about ${mark(fee,12)}. Lean encloses the exact charge between two rationals 10⁻³⁰ apart. We use the upper endpoint for E22 ≤ E21 − D and the lower one in the conservative test R &gt; ${direct?'':'m × '}(E21 − D − E20).</p>
      <p>R must also be positive. For example, 13 enters the pool with partner 15 = 3 × 5. It fails the base-2 test and remains a rejection at every later cutoff. More generally, each prime <i>q</i> ≥ 5 for which 3<i>q</i> − 2 is prime contributes a rejection. For a single family, the Hardy–Littlewood prediction for primes <i>q</i>, 3<i>q</i> − 2 gives about (2/3) H(x). Only one residue is lost modulo 3 instead of two, doubling the local factor. The range for <i>q</i> is one third as long. At scale <i>m</i>, the corresponding lower limit is 2<i>m</i>/3. This prediction is unproved. It does not constrain the displayed ranges.</p>
      <p>We solve these linear inequalities at each allowed multiplier using exact fractions. The example favors the trial E20, E21 and E22 in that order, then a nearby multiplier. The displayed ranges apply only to this sufficient test. Other ways of proving the conjecture may permit different estimates.</p>
      <p class="proofLinks">${link('calculator/LiveValues','Limit formulas')}${link('calculator/LateThreshold','Window implication')}${link('calculator/Export','Direct implication')}${link('src/PartnerCredit','Counting identity')}${link('src/QuarterCredit','Two-base bound')}${link('src/FirstMultiplier','Forecast comparison')}${link('src/TwinSpecification','Conjecture')}</p>`;
  }

  function valueFor(id,r) {
    const v=r.rates[id];
    switch(id) {
      case 'E1':return '≥ '+fmt(v,14,'down');
      case 'E2':return '≤ '+fmt(v,11,'up');
      case 'E3':return '≤ '+fmt(v,11,'up');
      case 'E4':return fmt(v,15,'up');
      case 'E7':return fmt(v)+' integers'+(v.cmp(181)<0?' · unproved':'');
      case 'E8':return '≥ '+fmt(r.fordSizes)+' proved<small class="conditionalCount">'+(r.s.list<181?'If proved':'With estimate')+' ≥ '+fmt(v)+'</small>';
      case 'I2':case 'I4':case 'I5':case 'I6':case 'I7':case 'I8':case 'I9':return '≥ '+fmt(v);
      case 'E9':return '≤ '+fmt(r.provenSix)+' proved<small class="conditionalCount">With estimate ≤ '+fmt(v)+'</small>';
      case 'E16':case 'E17':return '> '+fmt(v,8,'down')+' ppm';
      case 'E18':return '< '+fmt(v,11,'up');
      case 'E20':case 'E21':case 'E22':case 'E23':
        return (id==='E20'?'≤ ':'≥ ')+'<span class="number" title="'+escape(v)+'">'+fmt(v,15,id==='E20'?'up':'down')+'</span>';
      case 'I10':return '> '+fmt(v,6,'down')+' ppm';
      case 'I11':case 'I13':return v.cmp(1e12)>=0?'≈ '+fmt(v):'≤ '+fmt(v);
      case 'I12':return rows[id].value+' · '+fmt(v,2)+'× I10';
      case 'I14':return v?fmt(v)+'×':'None through 16×';
      case 'I15':return '≈ '+bigSci(v);
      case 'I18':return fmt(v);
      case 'I19':return fmt(v)+'×';
      case 'I20':return fmt(v,2)+'×';
      case 'I21':return '≤ '+fmt(v,8,'down')+' ppm';
      default:return rows[id].value;
    }
  }
  function filterRows(){
    const term=$('findBound').value.trim().toLowerCase();
    let showing=0,changed=0;
    for(const [id,,,,items] of clusters){
      let count=0;
      for(const k of items) {
        const row=$('bound-'+k),r=rows[k],diff=row.classList.contains('moved');
        if(diff)changed++;
        const matches=!term||[k,r.title,r.value,r.about,r.proof,$('value-'+k).textContent].join(' ').toLowerCase().includes(term);
        row.hidden=(!diff&&changedOnly)||!matches;
        if(!row.hidden)count++;
      }
      $('group-'+id).hidden=count===0;
      showing+=count;
    }
    $('changedOnly').textContent='Changed ('+changed+')';
    $('changedOnly').setAttribute('aria-pressed',String(changedOnly));
    $('noBounds').hidden=!!showing;
    if(changedOnly||term)$('resetSheet').disabled=false;
  }
  function updateAll(r) {
    for(const key of Object.keys(axes))updateSlider($('sheet-'+key),key,$('live-'+key),r);
    for(const id of ids) {
      const row=$('bound-'+id),x=r.rates[id],b=baseline.rates[id];
      const diff=x==null||b==null?x!==b:x.cmp(b)!==0;
      row.classList.toggle('moved',diff);
      const value=valueFor(id,r);
      if($('value-'+id).innerHTML!==value)$('value-'+id).innerHTML=value;
      const d=$('delta-'+id);
      if(diff&&x&&b){
        const delta=x.sub(b),v=delta.n<0n?delta.mul(-1):delta;
        const amount=v.d===1n&&v.cmp(1e12)<0?fmt(v):num(v,9);
        d.innerHTML=(delta.n>0n?'+':'−')+amount+(['E16','E17','I10','I21'].includes(id)?' ppm':['I12','I14','I19','I20'].includes(id)?'×':'');
        if(id==='E8'||id==='E9')d.textContent='Trial '+d.textContent;
        d.title='From '+b+' to '+x;
      }else {d.textContent=diff?'No positive margin':'';d.removeAttribute('title');}
    }
    $('name-I4').textContent='Recurring sizes through '+fmt(r.s.cut);
    $('scope-note-E8').textContent=TwinScenario.context('E8',r).about;
    $('name-E8').textContent='Distinct sizes through '+fmt(r.s.cut);
    $('scope-note-E9').textContent=TwinScenario.context('E9',r).about;
    $('name-E9').textContent='Gap divisible by '+fmt(6*r.s.scale);
    const entry=(name,text)=>$('summary-'+name).innerHTML=text;
    const trial=TwinTargets.assess(r,direct,pins.r);
    entry('partners',(direct?'The direct limit is <b>'+mark(r.keep,15)+' H(x)</b>.':'At '+r.s.m+'× the rejection limit is <b>'+mark(r.head,12)+' H(y)</b>. At Li’s price the separate E20 cap of '+fmt(r.alternateCap,15,'up')+' gives <b>'+mark(r.alternateHead,12)+' H(y)</b> with this E22. E20 edits leave that comparison fixed.')+' <strong>Joint estimate in the paper.</strong> The two savings give E22 ≥ '+fmt(r.matchedKeep,15,'down')+' and E23 ≥ '+fmt(r.matchedNarrow,14,'down')+' before manual entries. The K route requires the switched-product estimate.'+(direct?'':' With the grouped product estimate, the two E20 prices '+fmt(r.groupBase,15,'up')+' and '+fmt(r.groupSigned,15,'up')+' leave '+mark(r.groupHead,15)+' and '+mark(r.signedHead,15)+' H(y) respectively. The second also needs the stronger signed estimate.')+' No estimate on rejections is implied.'+(trial.precisionLimited?' This trial needs more precision.':trial.issues.includes('pool')?' E21 cannot supply that E22.':''));
    entry('scores','Smooth budget <b>'+fmt(r.smooth,8,'down')+' ppm</b>. The full auxiliary square costs over '+fmt(r.multiple,2,'down')+' times I10.');
    entry('wheel','At the trial price, <b>'+fmt(r.bill,6)+' ppm</b> '+(r.bill.cmp(r.smooth)>0?'exceeds':'fits within')+' the I21 budget. '+(r.selected.usesBlock?'The <a href="https://github.com/mingusb/twin-primes/blob/main/calculator/IntervalBound.lean">joint test through 67</a> improves the prefix count of <b>'+fmt(r.selected.min)+'</b>.':'Best last prime <b>'+(r.winner.p||'none')+'</b>.'));
    entry('labels','Synthetic ceilings only. Real late intervals require more starts. '+(r.residual.cmp(0)<0?'<b>Counts conflict.</b> Room is '+fmt(r.residual)+'.':'The smaller ceiling permits <b>'+fmt(r.residual)+'</b> starts in one class.'));
    entry('sizes','Lengths ≤ 166 <a href="https://github.com/mingusb/twin-primes/blob/main/calculator/Selection.lean">fail</a>. Lengths 167–180 are open here. The <a href="https://github.com/mingusb/twin-primes/blob/main/calculator/recurrence/Certified.lean">50-mark Lean proof</a> guarantees <b>'+fmt(r.fordSizes)+'</b> distinct sizes after arbitrarily long prime gaps. Ahmad’s bound gives '+fmt(r.formerSizes)+'. With the additional 34-mark prime estimates, a seven-class cover gives <b>'+fmt(r.certifiedSizes)+'</b> sizes. '+(r.s.list<181?'The E8 trial needs a new proof. ':'')+'I4 assumes all gaps ≤ 154 eventually stop.');
    entry('brun','The upper endpoint includes a tail of <b>'+fmt(r.tail,10)+'</b>, after overlap is removed.');
    entry('errors','I15 at block '+r.s.j+' saves a factor of <b>20.8</b>. For E26, the correction <i>s</i> ≈ '+TwinScenario.correction(r.s.v).toFixed(4)+'.');
    entry('special','These constraints describe recurring gap patterns. None supplies a numerical bound on the rejected partners in E22.');
    filterRows();
  }
  function refresh(r) {
    current=r;
    const invalid=activeFields().some(k=>own(error,k));
    reflectRoute(r,invalid||invalidLink);
    const fingerprint=[direct,r.s.m,r.cap,r.amount,r.keep,...fields.map(k=>pins[k]??'_'),...fields.map(k=>error[k]??'_')].join(':');
    if(fingerprint!==previous){
      previous=fingerprint;
      solution=invalid?null:solve(pins,r,direct);
      evaluateTrial(r,solution,invalid);
      $('intervals').innerHTML=ranges(solution,invalid);
      $('rationale').innerHTML=reasoning();
    }
    planner.paint(r,direct,pins,invalid||!!invalidLink);
    paintPins(r,solution,invalid);
    auto.refresh(invalid||invalidLink||planner.bad);
    updateAll(r);
  }
  function restore(){
    if(!location.hash.startsWith('#trial='))return false;
    try {
      const t=TwinScenario.decode(location.hash);
      planner.set(t.research,t.second,t.third);clear();direct=t.direct;pins=t.pins;
      Object.assign(state,inputs,t.settings,{loss:0});
      if(t.window){if(t.window.m!=null)pins.m=t.window.m;windowR=t.window.r;}
      if(t.directPin!=null)directR=t.directPin;
      return true;
    } catch {
      invalidLink=true;
      return false;
    }
  }
  restore();
  window.addEventListener('hashchange',()=>{if(restore())openTab('all');else if(invalidLink)calculate();});
  const flush=k=>{
    const f=$('trial-'+k);
    if(f.value.trim()==='')drop(k);
    else setPin(k,f.value);
    calculate();
  };
  $('pinRows').addEventListener('input',e=>{
    if(e.target.dataset.trial)flush(e.target.dataset.trial);
  });
  $('pinRows').addEventListener('focusout',e=>{
    const k=e.target.dataset.trial;
    if(k&&!error[k]&&e.target.value.trim()==='')e.target.value=fixedValue(k)==null?'':exact(fixedValue(k));
  });
  $('pinRows').addEventListener('keydown',e=>{
    const k=e.target.dataset.trial;
    if(k&&e.key==='Enter')e.target.blur();
    if(k&&e.key==='Escape'){drop(k);e.target.blur();calculate();}
  });
  $('catalog').addEventListener('input',e=>{if(e.target.dataset.slide){change(e.target.dataset.slide,+e.target.value);calculate();}});
  $('overview').addEventListener('click',e=>{
    const b=e.target.closest('button');if(!b)return;
    const d=b.dataset;
    if(d.open||b.closest('#research'))return;
    if(d.paper) {
      const values=Twin.paperRoute(d.paper);
      drop('c');
      setPin('a',exact(values.a));setPin('l',exact(values.l));
    } else if(d.pin) {
      const k=d.pin;
      if(own(pins,k)||error[k])drop(k);
      else setPin(k,fixedValue(k)??solution.value[k]);
    } else if(d.scale)setPin('m',d.scale);
    else if(d.release)d.release.split(',').forEach(drop);
    else if(d.method)chooseMethod(d.method==='direct');
    else if(d.seek) {
      changedOnly=false;$('findBound').value='';filterRows();
      const node=$('bound-'+d.seek);node.open=true;node.scrollIntoView({block:'center'});
      node.querySelector('summary').focus({preventScroll:true});return;
    } else if(b.id==='unpin')clear();
    else if(b.id==='resetSheet')reset();
    else if(b.id==='example')setPin('r',direct?'0.36':'0.40');
    else if(b.id==='useTarget'&&solution?.ok){
      for(const key of activeFields())setPin(key,solution.value[key]);
    }else if(b.id==='changedOnly'){changedOnly=!changedOnly;filterRows();return;}
    else if(b.id==='clearBound'){changedOnly=false;$('findBound').value='';filterRows();return;}
    else return;
    calculate();
  });
  $('findBound').addEventListener('input',filterRows);
  for(const b of document.querySelectorAll('.inspector button[aria-controls]'))b.onclick=()=>{
    const panel=$(b.getAttribute('aria-controls'));
    panel.hidden=!panel.hidden;
    b.setAttribute('aria-expanded',String(!panel.hidden));
  };
  $('copyTrial').onclick=async()=>{
    const hash=TwinScenario.encode(direct,pins,state,{windowR,directR,research:planner.values(),second:planner.second(),third:planner.third()});
    const link=(location.protocol==='file:'?TwinScenario.url:location.href.split('#')[0])+hash;
    if(location.protocol!=='file:')history.replaceState(null,'',hash);
    try {await navigator.clipboard.writeText(link);$('copyTrial').textContent='Link copied';}
    catch {window.prompt('Copy this scenario link',link);}
    setTimeout(()=>$('copyTrial').textContent='Copy scenario link',1800);
  };
  return {view,hasPins,change,reset,refresh,updateSlider,valueFor,
    get direct(){return direct;},get rejection(){return pins.r;},
    get invalid(){return invalidLink||activeFields().some(k=>own(error,k));},
    directChart:r=>chartBudget(r,null)
  };
};
})();
