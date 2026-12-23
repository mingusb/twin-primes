/* Sweep proof levels without promoting a conditional result into a proved count. */
(()=>{
'use strict';
const el=id=>document.getElementById(id);
const fields={error:'Signed error · min',d:'Triples · max',f:'Far share · max',s:'Signed share · max',w:'Score · max'};
const data=TWIN_DATA.tripleSweep;
const mid=TwinJoint.middlePrices;
const proof=(file,title)=>'<a href="../calculator/'+file+'" target="_blank" rel="noopener">'+title+' ↗</a>';
const html=`<details id="levelDetails">
  <summary>Compare three or four filters <span id="levelLabel"></span></summary>
  <p>Filter C keeps a prime <i>p</i> when every prime factor of <i>p</i> + 2 exceeds (2<i>X</i> + 2)<sup>3/11</sup>.
    It is stricter than A and B. Optionally add a filter at 13/50 between A and B. Each column below uses the same interval and forecast M.</p>
  <div class="levelPick"><label for="levelMiddle">13/50 filter</label><select id="levelMiddle">
    ${mid.map((d,i)=>'<option value="'+i+'">'+(i?(i<6?'Direct':'Optional estimate')+' · '+(5*4**((i-1)%5))+' regions · '+d:'Off')+'</option>').join('')}
  </select></div>
  <div id="levelInputs">${Object.entries(fields).map(([k,label])=>'<label>'+label+'<input id="level-'+k+'" type="text" inputmode="text" autocomplete="off" maxlength="200" placeholder="'+(k==='d'?data.provedCap:k==='error'?'0 · trial':'Unknown')+'"></label>').join('')}</div>
  <p>A higher level counts more arithmetic progressions. The error measures how much the signed sum of actual counts differs from its main term. Enter a lower bound on this error divided by M. The blank field tests zero separately at each level. That assumption remains unproved.</p>
  <div id="levelStatus" role="status"></div><div id="levelResults"></div>
  <details><summary>What if the three-factor estimate improves?</summary>
    <p>Lean proves the three-factor count is eventually at most ${data.provedCap} × M. Matching the earlier target would require a reduction of at least ${data.reductionFloor}%. The table shows which <i>hypothetical</i> distribution levels suffice. The three-factor level and survivor level concern different sums.</p>
    <div class="levelWrap"><table id="regionTable"><thead><tr><th>Regions</th><th>First level for target</th><th>Upper sum at 0.615</th><th>First joint level</th></tr></thead>
    <tbody>${data.rows.map(r=>'<tr><th>'+r.pieces.toLocaleString('en-US')+'</th><td>'+r.first+'</td><td>'+r.caps['0.615']+'</td><td>'+r.firstJoint+'</td></tr>').join('')}</tbody></table></div>
    <p>“First” uses steps of one billionth. The joint column tests whether survivors would outnumber triples plus five times the close products, assuming the same exponent works for both sums and the signed error is nonnegative. It leaves the twin question open.</p>
  </details>
  <div class="proofLinks">${proof('Chain.lean','Optimal count')}${proof('ChenZero.lean','Why zero still fits')}${proof('close/Strip/LevelSweep.lean','Error terms')}${proof('ChenSweep.lean','Three-factor integral')}</div>
</details>`;

function create(redraw){
  const box=el('levelDetails'), menu=el('levelMiddle');
  const field=k=>el('level-'+k);
  let bad=false;
  function values(){
    const a={};
    for(const k of Object.keys(fields))if(field(k).value.trim())a[k]=field(k).value.trim();
    if(menu.value!=='0')a.middle=Number(menu.value);
    return Object.keys(a).length?a:undefined;
  }
  function set(t){
    for(const k of Object.keys(fields))field(k).value=t?.[k]??'';
    menu.value=String(t?.middle??0);
    box.open=!!t;
    bad=false;
  }
  box.addEventListener('input',redraw);
  function paint(z,lower,safe,threshold){
    const label=el('levelLabel'), out=el('levelResults'),status=el('levelStatus');
    let sweep;
    try{
      if(!z)throw Error('Check filters A and B first.');
      sweep=TwinJoint.levels(z,values());
      bad=false;
    }catch(e){
      label.textContent='Check the trial';
      status.textContent=e.message;status.dataset.state='invalid';out.textContent='';bad=true;return;
    }
    const positive=sweep.trials.filter(r=>r.status==='positive'), conflict=sweep.trials.some(r=>r.status==='contradiction');
    label.textContent=conflict?'Check conflicting bounds':positive.length?positive.length+' conditional positives':'Zero twins still fit';
    status.dataset.state=conflict?'invalid':'ok';
    status.textContent=conflict?'Some entries exceed the twin ceiling. They cannot support a conclusion.':
      positive.length?'A positive trial needs proofs of the signed error and of all the bounds it uses. The proved twin floor remains zero.':
      'Zero twins fit every row. Far products can account for the survivors left after removing triples and close products.';
    const cells=sweep.trials.map(t=>{
      const target=t.strictTargets;
      const content=[t.level,lower(t.margin,9),target.f?.cmp(0)>0?threshold(target.f,'f'):'No room',
        target.s?.cmp(-1)>0?safe(target.s,7):'No room',safe(target.w,7),
        t.status==='contradiction'?'Conflict':lower(t.minimum,10)];
      const names=['Level','Room / M','Far share below','Signed share below','Score below','Trial twins / M'];
      return '<tr data-state="'+t.status+'">'+content.map((v,i)=>i?'<td data-cell="'+names[i]+'">'+v+'</td>':'<th scope="row">'+v+'</th>').join('')+'</tr>';
    }).join('');
    out.innerHTML=`<p>Using the tighter caps from the worksheet and the proofs, close products ≤ <b>${safe(sweep.nearCap,12,true)}</b> × M and C triples ≤ <b>${safe(sweep.tripleCap,12,true)}</b> × M. ${sweep.usesTrialNear||sweep.usesTrialTriple?'At least one tighter cap is a trial.':''}
      ${sweep.middleTrial?'The 13/50 filter uses an unproved survivor floor of '+sweep.middleTrial.h+' × M.':''}</p>
      <table id="levelTable"><thead><tr><th>Level</th><th>Room / M</th><th>Far share below</th><th>Signed share below</th><th>Score below</th><th>Trial twins / M</th></tr></thead><tbody>${cells}</tbody></table>
      <p><b>Room</b> is the lower bound for filter C after subtracting triples and five times the close-product cap. Positive room alone cannot guarantee a twin. The next three columns are alternative strict targets for C alone. The last column is the exact minimum allowed by all active filters, rounded down for display.</p>
      <p>The far share counts widely separated two-factor partners among the survivors left after removing triples. The signed share counts even minus odd numbers of prime factors, divided by all survivors. The score gives −9, 3 and −1 points to partners with one, two and three prime factors, respectively, and divides the total by M.</p>`;
  }
  return {set,paint,values,get bad(){return bad;}};
}
globalThis.TwinLevelsUI={html,create};
})();
