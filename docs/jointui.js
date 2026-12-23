/* The second filter uses the common M, close count and twin count.
   No research input is moved into the rejection test. */
(()=>{
'use strict';
const el=id=>document.getElementById(id);
const J=TwinJoint;
const fields={h:'Survivors · min',d:'Three factors · max',f:'Far share · max',s:'Signed share · max',w:'Score · max'};
const names={far:'far share',parity:'signed share',score:'weighted sum',scoreOnly:'weighted sum and triple cap'};
const fmtKey=k=>'Filter '+k[0]+' · '+names[k.slice(2)];
const html=`<details id="jointDetails">
    <summary>Combine two filters <span id="jointPreview"></span></summary>
    <p>Filter A is the fourth-root test above. Filter B requires every prime factor of <i>p</i> + 2 to exceed (2<i>X</i> + 2)<sup>4/15</sup>. It can discard triples and far products. It keeps all twins and all close products when <i>X</i> ≥ 5.</p>
    <div class="researchActions pairPresets">
      <button data-combine="far">Load 79% example</button>
      <button data-combine="fine">Load 80% example</button>
      <button data-combine="strip">Load 83% strip example</button>
      <button data-combine="widest">Load 89% example</button>
      <button data-combine="parity">Load ⅛ signed example</button>
      <button data-combine="none">Reset both filters</button>
    </div>
    <p class="jointHint">Examples replace both sets of estimates. The rejection pins stay fixed. All estimates here require proof.</p>
    <div id="jointResult" aria-live="polite"></div>
    <h3>Filter B estimates</h3>
    <p>Both filters use the close-product cap from A. B has its own lower count, triple cap and tests. Enter shares as fractions or decimals.</p>
    <div id="jointInputs">${J.keys.map(k=>`<label for="second-${k}">${fields[k]}<input id="second-${k}" autocomplete="off" maxlength="200" data-second="${k}" placeholder="Unknown"></label>`).join('')}</div>
    <div class="researchActions">
      <button data-combine="edit">Edit filter A</button><button data-combine="clear">Clear B tests</button>
    </div>
    <p id="stripCaution"></p>
    <div id="jointEvidence"></div>
    <div class="proofLinks">
      <a href="https://github.com/mingusb/twin-primes/blob/main/calculator/Nested.lean" target="_blank" rel="noopener">Lean proof ↗</a>
      <a href="https://github.com/mingusb/twin-primes/blob/main/calculator/joint_check.py" target="_blank" rel="noopener">Optimizer checks ↗</a>
      <a href="https://github.com/mingusb/twin-primes/blob/main/calculator/strategy.md#combining-two-filters" target="_blank" rel="noopener">Derivation and sources ↗</a>
    </div></details>`;
function create(root,redraw,loadA,tag,threshold,exact,lower){
  const node=el('jointDetails');
  let raw={},bad=false;
  function set(b){
    raw={...J.proposed,...(b??{})};
    for(const k of J.keys)el('second-'+k).value=raw[k]??'';
    node.open=!!b;bad=false;
  }
  set();
  const values=()=>Object.fromEntries(Object.entries(raw).filter(([,v])=>v!==''&&v!=null));
  function paint(a,cap,otherError){
    const result=el('jointResult'),preview=el('jointPreview'),evidence=el('jointEvidence');
    const strip=el('stripCaution');
    strip.textContent='';strip.hidden=true;
    let z;bad=false;
    try{
      if(otherError)throw Error('Correct the first filter or the rejection inputs to resume this comparison.');
      if(!raw.h||!raw.d)throw Error('Fill in both counts for filter B.');
      z=J.solve(a,values(),cap);
    }catch(e){
      bad=true;node.dataset.status='invalid';preview.textContent='Check inputs';evidence.textContent='';
      result.textContent=e.message;return;
    }
    const narrow=TWIN_DATA.pricing['1/4'].closeCeilings.at(-1);
    if(!z.values.A.n.cmp(narrow)){
      strip.hidden=false;
      strip.innerHTML='The cap '+narrow+' would follow on arbitrarily late intervals from a separate estimate on products with factor ratio exponent 99/101. An estimate at 3/4 does not supply it. Other bounds must apply on those same intervals. See the <a href="https://github.com/mingusb/twin-primes/blob/main/calculator/CloseStrip.lean" rel="noopener" target="_blank">conditional proof ↗</a>.';
      if(!z.values.A.d.cmp(TWIN_DATA.pricing['1/4'].withOptionalBoxPrice.at(-1)))
        strip.append(' The 89% example also assumes the stronger survivor estimate and a separate bound on each region of the triple count.');
    }
    const {minimum:T,alone,gain,status,targets,values:v,table,transfers,active}=z;
    node.dataset.status=status;
    const trial=status==='contradiction'?'Bounds conflict with E20':T.n?'Positive if proved':'Zero still fits';
    preview.textContent=status==='contradiction'?'Check E20':gain.n?'Combining helps':T.n?'Conditional result':'Try the 79% example';
    const pos=gain.n?'Combining the estimates raises the lower bound by <b>'+lower(gain,10)+'</b> forecast units.':'Combining the estimates leaves the better individual minimum unchanged.';
    const score=active.map(fmtKey).join(' or ');
    let reason='';
    if(status==='contradiction')reason='The joint minimum '+exact(T)+' is greater than the E20 cap of '+exact(z.cap)+'. The estimates cannot all hold as stated.';
    else {
      reason=pos+(score?' The tight test is <b>'+score+'</b>.':'');
      if(transfers.poolToA.n)
        reason+=' After removing triples, B guarantees <b>'+lower(z.floors.B,8)+'</b> forecast units. A contains all of these, raising its own floor by <b>'+lower(transfers.poolToA,8)+'</b>.';
      if(transfers.triples.n)reason+=' The cap on A triples lowers the B triple cap by '+lower(transfers.triples,8)+'.';
      if(transfers.commonToB.n)reason+=' A requires enough twins and close products to raise B’s pool floor by '+lower(transfers.commonToB,8)+'.';
    }
    const card=(title,x,id)=>'<div><small>'+title+'</small><b id="'+id+'">'+lower(x,10)+'</b></div>';
    const fmt=x=>x.round(10).cmp(x)===0?tag(x,10):exact(x);
    let arithmetic='';
    if(active.includes('A.far')&&v.A.f!=null){
      arithmetic='<div class="calculationLine"><small>After removing triples, subtract the largest allowed share of far products and the close-product cap.</small><span>(1 − '+fmt(v.A.f)+') × '+fmt(z.floors.A)+' − '+fmt(v.A.n)+' = <b>'+fmt(T)+'</b></span></div>';
    }else if(active.includes('B.parity')){
      arithmetic='<div class="calculationLine"><small>At least this many partners have an odd factor count after subtracting the triple cap.</small><span>(1 − ('+fmt(v.B.s)+')) × '+fmt(z.floors.B.add(z.caps.B))+' ÷ 2 − '+fmt(z.caps.B)+' = <b>'+fmt(T)+'</b></span></div>';
    }
    result.innerHTML=`<div class="jointCards">${card('A alone',alone.A,'aloneA')}${card('B alone',alone.B,'aloneB')}${card('Together',T,'jointMinimum')}</div>
    <p><b>${trial}.</b> ${reason}</p>${arithmetic}`;
    const choices=[];
    const t=targets.A.f;
    if(t?.cmp(0)>0)choices.push('a far share in A below <b>'+threshold(t,'f')+'</b>');
    if(targets.B.s?.cmp(-1)>0)choices.push('a signed share in B below <b>'+threshold(targets.B.s)+'</b>');
    const numbers=Object.entries({U:'Survivors',P:'After triples',D:'Triples',N:'Close',F:'Far',T:'Twins'}).map(([id,name])=>
      '<tr><th scope="row">'+name+'</th><td>'+tag(table.A[id],8)+'</td><td>'+tag(table.B[id],8)+'</td></tr>').join('');
    const prices=J.comparePrices(a,values(),cap);
    const priceRows=prices.map(row=>'<tr><th scope="row">'+row.pieces.toLocaleString('en-US')+'</th><td>'+row.d+'</td><td>'+lower(row.trial,10)+(row.status==='contradiction'?' (conflict)':'')+'</td></tr>').join('');
    evidence.innerHTML=`<h3>Where the two counts meet</h3>
      <p>${choices.length?'To rule out zero, a sufficient target is '+choices.join(' or ')+'. These cutoffs use the count estimates and any transfer shown above.':'The current estimates leave no room for either displayed share test.'} The proposed B counts still need analytic proofs.</p>
      <div class="jointTables"><table><caption>One minimizing example in forecast units${status==='contradiction'?', before E20':''}</caption><thead><tr><th scope="col">Partners</th><th scope="col">Filter A</th><th scope="col">Filter B</th></tr></thead><tbody>${numbers}</tbody></table>
      <table><caption>Trial minimum as the triple estimate changes</caption>
      <thead><tr><th scope="col">Regions</th><th scope="col">B triple cap</th><th scope="col">Minimum</th></tr></thead>
      <tbody>${priceRows}</tbody></table></div>
      <p>Displayed minima are exact or rounded down. The second table tries B’s proposed survivor floor of ${J.fine.h} and successively finer estimates of its triples. It keeps all other inputs fixed. The number of regions describes the numerical integration, not the number of prime intervals. These estimates still need a proof about primes.</p>
      <p>The same <i>X</i> must work for both filters on arbitrarily late intervals. The decimals describe normalized counts, so they need not be integers.</p>`;
    return z;
  }
  node.addEventListener('input',e=>{
    if(!e.target.dataset.second)return;
    raw[e.target.dataset.second]=e.target.value.trim();redraw();
  });
  node.addEventListener('click',e=>{
    const which=e.target.closest('button')?.dataset.combine;if(!which)return;
    if(which==='edit'){
      el('assumptionDetails').open=true;el('research-f').focus();return;
    }
    if(which==='clear'){
      for(const k of ['f','s','w'])raw[k]=el('second-'+k).value='';
    }else if(which==='strip'||which==='widest'){
      const p=TWIN_DATA.pricing['1/4'],n=p.closeCeilings.at(-1);
      const mixed=which==='strip';
      loadA(mixed?{f:'0.83',n}:{f:'0.89',h:p.survivorFloor,d:p.withOptionalBoxPrice.at(-1),n});
      set(mixed?J.fine:{});
    }else{
      loadA(which==='far'?{f:'0.79'}:which==='fine'?{f:'0.8'}:{});
      set(which==='parity'?{s:'1/8'}:which==='fine'?J.fine:{});
    }
    redraw();
  });
  return {set,paint,get bad(){return bad;},values:()=>node.open||J.keys.some(k=>(raw[k]??'')!==(J.proposed[k]??''))?values():undefined};
}
globalThis.TwinJointUI={html,create};
})();
