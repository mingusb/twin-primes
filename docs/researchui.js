/* A common, reproducible view of the constraint experiment. */
(() => {
'use strict';
const {q}=Twin;
const R=TwinResearch;
const el=id=>document.getElementById(id);
const pretty=(v,n=6,dir='nearest')=>v==null?'—':q(v).str(n,dir).replace(/(\.\d*?)0+$/,'$1').replace(/\.$/,'');
const frac=(v,n=6,dir='nearest')=>{
  if(v==null)return '—';
  const x=q(v);
  if(x.n!==0n&&x.mul(x.n<0n?-1:1).round(n,'down').n===0n){
    const {mantissa,power}=x.scientific();
    return pretty(mantissa,4,dir)+'e'+power;
  }
  return pretty(x,n,dir);
};
const label={h:'Survivors · min',d:'Three factors · max',n:'Close products · max',f:'Far share · max',s:'Signed share · max',w:'Score · max'};
const short={far:'Far share',sign:'Signed share',moment:'Score',farMoment:'Far share + score',signMoment:'Signed share + score',momentLimit:'Score + triple count'};
const tag=(v,n=6)=>v==null?'—':'<span title="'+v+'">'+frac(v,n)+'</span>';
// Keep the displayed guarantee below or equal to the exact rational.
const lower=(v,n=6)=>v==null?'—':'<span title="'+v+'">'+frac(v,n,'down')+'</span>';
const share=(x,n=4)=>tag(q(x).mul(100),n)+'%';
const exact=v=>String(q(v)).replace('-','−');
// A sufficient numerical target must stay on the safe side of a strict inequality.
const safe=(v,n=7,up=false)=>{
  if(v==null)return '—';
  let r=q(v).round(n,up?'up':'down');
  if((!r.n&&q(v).n)||(!r.cmp(-1)&&q(v).cmp(-1)))return '<span title="'+v+'">'+exact(v)+'</span>';
  return '<span title="'+v+'">'+pretty(r,n)+'</span>';
};
const threshold=(v,kind)=>v==null?'No cutoff':kind==='f'?safe(q(v).mul(100),4)+'%':safe(v);
const src='https://github.com/mingusb/twin-primes/blob/main/';
const routeLinks={
  far:['Twins after removing three-factor partners','src/FactorTarget.lean'],
  sign:['Signed sums over surviving partners','calculator/Strategy.lean'],
  moment:['Three weights on one interval','src/ShiftTest.lean']
};
const attrs='target="_blank" rel="noopener"';
const reference=(path,text)=>'<a '+attrs+' href="'+(path.startsWith('https:')?path:src+path)+'">'+text+' ↗</a>';
globalThis.TwinPlanner=(redraw)=>{
  const root=el('research');
  let raw={},bad='',cached;
  root.innerHTML=`<div class="topline researchCap"><span class="kicker"><i></i> Research priorities</span>
      <div class="modelSwitch"><button data-model="standard">Original estimates</button><button data-model="proposal">Proposed refinement</button></div></div>
    ${TwinSurfaceUI.html}
    ${TwinLevelsUI.html}
    <div class="researchHeadline"><div><h2 id="strategyTitle"></h2><p id="strategyLead"></p></div>
      <div class="minCount"><span>Filter A alone · minimum twins / M</span><strong id="minimumCount"></strong><small id="strategyState"></small></div></div>
    <div class="strategies" id="strategies"></div>
    <p class="contextNote" id="contextNote"></p>
    <details id="assumptionDetails"><summary>Set simultaneous bounds and inspect the counts</summary>
      <p>Take primes <i>p</i> between <i>X</i> and 2<i>X</i>, excluding <i>X</i>. Keep <i>p</i> if every prime factor of <i>p</i> + 2 exceeds (2<i>X</i> + 2)<sup>1/4</sup>. A surviving partner has one, two or three prime factors, counted with repetition. One factor means a twin pair.</p>
      <div id="researchInputs">${R.inputs.map(k=>`<label for="research-${k}">${label[k]}<input type="text" inputmode="text" id="research-${k}" data-estimate="${k}" maxlength="200" autocomplete="off" placeholder="Unknown" aria-describedby="definition-${k}"></label>`).join('')}</div>
      <div class="researchActions"><button data-test="far">Try 72% far</button><button data-test="parity">Try even ≤ odd</button><button data-test="moment">Try score 0</button><button data-test="none">Clear trial limits</button></div>
      <div id="researchError" role="alert" hidden></div>
      <div id="witness"></div>
      <div id="sensitivity"></div>
      <div class="researchDefinitions">${R.inputs.map(k=>`<p id="definition-${k}"><b>${label[k]}</b> ${R.definitions[k]}</p>`).join('')}</div>
      <p>Shares use decimals or fractions, so 0.72 and 18/25 both mean 72%. M is the forecast 2C₂X / log² X. Counts are divided by M unless they are shares. A blank test adds no restriction. Every bound must hold together on the same arbitrarily late intervals. The E20 check uses the resulting upper limit of twice E20. Hover over a number for its exact fraction.</p>
      <div class="proofLinks">${reference('calculator/Strategy.lean','Lean deductions')}${reference('calculator/strategy_check.py','Independent checks')}${reference('calculator/strategy.md','Definitions and hypotheses')}</div>
    </details>
    ${TwinJointUI.html}
    <details id="routeEvidence"><summary>Why this search comes first</summary>
      <div class="routeEvidence" id="routeEvidenceBody"></div>
      <div class="proofLinks">${Object.values(routeLinks).map(([title,path])=>reference(path,title)).join('')}${reference('calculator/strategy.md','Research map')}</div>
    </details>`;
  const input=k=>el('research-'+k);
  function primary(values={}){
    raw={...values};bad='';cached=null;
    R.read(raw);
    for(const k of R.inputs)input(k).value=raw[k]??R.presets.standard[k]??'';
  }
  const joint=TwinJointUI.create(root,redraw,primary,tag,threshold,exact,lower);
  const levels=TwinLevelsUI.create(redraw);
  function set(values={},second,third){primary(values);joint.set(second);levels.set(third);}
  set();
  const is=(v,p)=>['h','d','n'].every(k=>!v[k].cmp(R.presets[p][k]));
  function paint(r,direct,pins,invalid=false){
    const fingerprint=JSON.stringify([String(r.cap),String(r.amount),String(r.keep),r.s.m,direct,String(pins.r),raw,invalid,joint.values(),levels.values(),Array.from(el('jointInputs').querySelectorAll('input'),x=>x.value)]);
    if(cached===fingerprint)return;
    cached=fingerprint;
    let z;
    try{
      if(invalid)throw Error('Correct the invalid entry in Rejection targets or reset the worksheet.');
      if(['h','d','n'].some(k=>raw[k]===''))throw Error('Supply all three count bounds or choose a preset.');
      z=R.solve(raw,r.cap);bad='';
    }
    catch(e){bad=e.message;}
    const combined=joint.paint(raw,r.cap,bad);
    globalThis.TwinMomentUI?.update(bad ? null : combined);
    TwinSurfaceUI.paint(combined,r,direct,pins,tag,threshold,lower,safe);
    levels.paint(combined,lower,safe,threshold);
    el('researchError').hidden=!bad;
    el('researchError').textContent=bad;
    const body=el('routeEvidenceBody');
    if(bad){
      root.dataset.status='invalid';
      el('strategyTitle').textContent='Check the trial bounds';
      el('strategyLead').textContent=bad;
      for(const id of ['strategies','minimumCount','strategyState','witness','sensitivity','contextNote'])el(id).textContent='';
      body.textContent='Fix the inputs to compare search directions.';return;
    }
    const {minimum,table,values:v,targets,need,status,next,cuts}=z;
    const close=k=>{
      const x=v[k],y=targets[k];
      if(x==null||y==null)return false;
      const delta=x.sub(y);
      return delta.cmp('-0.00001')>0&&delta.cmp('0.00001')<0;
    };
    const cutText=k=>close(k)?exact(targets[k]):threshold(targets[k],k);
    function compare(k,unit){
      if(v[k]==null)return unit;
      const verdict={below:'Below cutoff',equal:'At cutoff · zero fits this test',above:'Above cutoff',unavailable:'No feasible cutoff'}[cuts[k]];
      const value=close(k)?exact(v[k]):k==='f'?share(v[k]):tag(v[k],7);
      return verdict+' · '+value;
    }
    const refined=is(v,'proposal'),standard=is(v,'standard');
    for(const b of root.querySelectorAll('[data-model]'))b.setAttribute('aria-pressed',String(is(v,b.dataset.model)));
    root.dataset.status=status;
    const far=targets.f!=null&&targets.f.cmp(0)>0;
    const baseline=TwinTargets.assess(r,direct,pins.r);
    const name={far:'Count partners with widely separated prime factors',sign:'Test the parity of the surviving partners',supply:'Tighten the survivor and triple counts',verify:'Check the assumptions behind this positive margin',review:'These inputs conflict with the twin ceiling'};
    el('strategyTitle').textContent=name[next];
    const winner=z.tight.map(k=>short[k]).join(', ');
    let lead={
      far:'Start with a prime <i>p</i> and test its partner <i>p</i> + 2. Remove partners with a small prime factor or three factors. Of the rest, show that fewer than <b>'+cutText('f')+'</b> are products of two primes far apart in size.',
      sign:'The far-share test has no room. A signed share below <b>'+cutText('s')+'</b> would suffice. Count even-factor partners minus odd-factor partners, then divide by all survivors.',
      supply:'The allowed number of three-factor partners can absorb the entire lower count. Raise the survivor floor or reduce that allowance before using a share test.',
      verify:'The strongest constraint is <b>'+winner+'</b>. A proof needs all estimates it uses to hold on the same intervals at arbitrarily large sizes.',
      review:'The minimum <b>'+exact(minimum)+'</b> exceeds the E20 ceiling of <b>'+exact(z.cap)+'</b> forecast units. Check populations and units before using these inputs.'
    };
    if(combined?.status==='positive'&&status==='allows-zero'){
      el('strategyTitle').textContent='What changes when we add filter B?';
      const source=combined.active.includes('A.far')&&combined.transfers.poolToA.n?
        'B guarantees more candidates after removing triples. This raises A’s sufficient far-share cutoff to '+threshold(combined.targets.A.f,'f')+'. ':
        'The second filter supplies a constraint missing from A alone. ';
      el('strategyLead').innerHTML=source+'The cards below show filter A alone. Expand “Combine two filters” to compare.';
    }else el('strategyLead').innerHTML=lead[next];
    el('minimumCount').innerHTML=lower(minimum,8);
    el('strategyState').textContent=status==='positive'?'Conditional on the inputs':status==='contradiction'?'Incompatible with E20':'Zero still fits the bounds';
    const routes=[
      ['f','Far products',far?'Below '+cutText('f'):'Needs better inputs','Share after removing triples','far'],
      ['s','Factor parity',targets.s.cmp(-1)>0?'Below '+cutText('s'):'Needs better inputs','Even minus odd, per survivor','sign'],
      ['w','Weighted sum','Below '+cutText('w'),'Points per forecast unit','moment']
    ];
    el('strategies').innerHTML=routes.map(([k,title,cut,unit,which])=>`<button class="strategy" data-route="${k}" data-picked="${String(next===which||z.tight.includes(which))}">
     <span>${title} <i>↘</i></span><strong>${cut}</strong><small>${compare(k,unit)}</small></button>`).join('');
    el('contextNote').innerHTML=(refined?'<b>Unverified proposal.</b> The improved survivor and triple estimates still need analytic proofs.':standard?'<b>Conditional test.</b> The original sieve estimates are assumptions in Lean.':'<b>Custom inputs.</b> Each new estimate needs a proof.')+' Each card gives a strict cutoff, exact or rounded down, with the other two tests left open. A trial cannot prove the conjecture.';
    const counts=[['Survivors','U'],['Triples','D'],['Close products','N'],['Far products','F'],['Twins','T']];
    el('witness').innerHTML='<h3>'+(status==='contradiction'?'Minimum before applying E20':minimum.n?'Smallest compatible count':'How zero twins can fit')+'</h3><div class="countTable">'+counts.map(([name,k])=>'<div><small>'+name+' · '+k+'</small><b>'+tag(table[k],8)+'</b></div>').join('')+'</div><p>This is one mathematical example in forecast units. The four categories add up to all survivors. The example uses the bounds you entered. It is not a sample of primes.</p>';
    const pivots=[];
    if(v.f!=null&&v.f.cmp(1)<0)pivots.push('Far share needs a survivor floor above '+safe(need.hFar,7,true)+', a triple cap below '+safe(need.dFar)+' or a close-product cap below '+safe(need.nFar)+'.');
    if(v.s!=null&&v.s.cmp(1)<0)pivots.push('Parity needs a survivor floor above '+safe(need.hSign,7,true)+' or a triple cap below '+safe(need.dSign)+'.');
    if(v.w!=null)pivots.push(!need.hWeight.n?'The score alone suffices for any positive survivor floor with a triple cap below '+safe(need.dWeight)+'.':'The score alone suffices with a survivor floor above '+safe(need.hWeight,7,true)+' or a triple cap below '+safe(need.dWeight)+'.');
    el('sensitivity').innerHTML=pivots.length?'<h3>Change one estimate at a time</h3><p>'+pivots.join(' ')+' The other inputs stay fixed. A negative count cap is impossible.</p>':'';
    const alt=R.solve(R.presets.proposal);
    body.innerHTML=`<p><b>1. Count far products.</b> A partner <i>n</i> = <i>qr</i> with <i>q</i> ≤ <i>r</i> is far when <i>n</i><sup>99</sup> &gt; <i>q</i><sup>200</sup>. Of the 99,121 candidates left after removing triples in the interval from ten to twenty million, 49,705 were far. That finite check suggests a testable target. It gives no estimate for all large intervals.</p>
      <p><b>2. Audit the sieve inputs.</b> Under the ${reference('calculator/strategy.md','proposed estimates')}, the share limit rises to ${threshold(alt.targets.f,'f')}. The ${reference('https://arxiv.org/pdf/2505.00653v2#page=20','distribution theorem')} behind E19 suggests one ingredient. The extension to this population needs separate verification.</p>
      <p><b>3. Look for cancellation on this exact set.</b> ${reference('https://arxiv.org/pdf/2612.15815#page=3','Hughes')} studies multiplicative functions at shifted primes. Check the error scale and the factor cutoff before using a result on these survivors. A bound on all shifted primes need not persist after filtering.</p>
      <p><b>Why not start with the rejection budget?</b> ${baseline.below?'One predicted family alone would require R ≥ '+lower(baseline.predicted)+' in the trial below, beyond its budget.':'These settings pass the comparison with one predicted family. Other small factors can also create rejections.'} The small-factor filter removes this family at large sizes. The ranking reflects which quantities we can isolate, not a probability of success.</p>`;
  }
  root.addEventListener('input',e=>{
    const k=e.target.dataset.estimate;if(!k)return;
    raw[k]=e.target.value.trim();redraw();
  });
  root.addEventListener('click',e=>{
    const b=e.target.closest('button');if(!b)return;
    if(b.id==='showTests'){
      el('surfaceDetails').open=true;el('surfaceDetails').scrollIntoView({block:'start'});
      el('surfaceDetails').querySelector('summary').focus({preventScroll:true});return;
    }
    const {route,model,test}=b.dataset;
    if(route){el('assumptionDetails').open=true;input(route).focus();return;}
    if(model){raw={...raw,...R.presets[model]};for(const k of ['h','d','n'])input(k).value=raw[k];}
    if(test){Object.assign(raw,test==='none'?{f:'',s:'',w:''}:test==='far'?{f:'.72'}:test==='parity'?{s:'0'}:{w:'0'});for(const k of ['f','s','w'])input(k).value=raw[k]??'';}
    redraw();
  });
  return {set,paint,second:joint.values,third:levels.values,get bad(){return !!bad||joint.bad||levels.bad;},values:()=>Object.fromEntries(Object.entries(raw).filter(([,v])=>v!==''&&v!=null))};
};
})();
