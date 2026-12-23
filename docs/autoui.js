/* All comparisons are computed locally. No input is silently applied. */
(()=>{
'use strict';
const $=k=>document.getElementById(k);
const esc=x=>String(x).replaceAll('&','&amp;').replaceAll('<','&lt;').replaceAll('>','&gt;').replaceAll('"','&quot;');
const names={fixed:'Needs new input',pinned:'Pinned',trial:'Needs proof',available:'Available',retained:'No gain',scale:'Scale only',witness:'Check witness',conflict:'Conflict'};
const value=x=>'<span title="'+esc(x.exact??x.text)+'">'+esc(x.text)+'</span>';
const patchText=p=>p.map(x=>esc(x.name)+' '+esc(x.before)+' → '+esc(x.after)).join(' · ');
function row(v){
  const unit=v.unit?' '+esc(v.unit):'';
  const affected=v.effects.map(x=>x.id+' '+value(x.from)+' → '+value(x.to)).join(' · ');
  return '<article class="autoRow" data-key="'+v.id+'" data-kind="'+v.status+'"><div class="autoId">'+v.id+'</div>'+
    '<div class="autoName"><b>'+esc(v.title)+'</b><small>'+esc(v.direction==='fixed'?'Fixed statement':v.direction+' is better')+unit+'</small></div>'+
    '<div class="autoStart">'+value(v.start)+'</div><div class="autoEnd">'+value(v.best)+'</div>'+
    '<div class="autoKind">'+names[v.status]+'</div>'+
    '<div class="autoWhy">'+(v.changes.length?'<b>'+patchText(v.changes)+'.</b> ':'')+esc(v.need)+
    (affected?'<div class="autoEffect">Also changes '+affected+'.</div>':'')+
    '<details><summary>Scope and source</summary>'+esc(v.scope)+' Reference: '+esc(v.reference)+'. '+
    (v.checked? v.checked+' evaluations. ':'The current formula supplies no alternate input. ')+
    '<a href="https://github.com/mingusb/twin-primes/blob/main/'+esc(v.proof)+'" target="_blank" rel="noopener">'+esc(v.proof)+' ↗</a></details></div></article>';
}
globalThis.TwinAutoUI=(read,apply)=>{
  const box=$('autoSearch');
  box.innerHTML='<div class="autoTop"><div><h2>Search both tables</h2><p>Compare all 49 bounds at the current settings. Pinned values stay fixed.</p></div><button type="button" id="autoGo">Search for improvements</button></div>'+
    '<div id="autoStatus" role="status"></div><div id="autoBody" hidden>'+
    '<div class="autoActions"><button type="button" id="autoCombine">What if proved?</button><button type="button" id="autoExport">Download results ↓</button><button type="button" id="autoHide">Close results</button></div>'+
    '<div id="autoCascade" hidden></div><div id="autoInsights"></div>'+
    '<div class="autoFilter"><label>Show <select id="autoFilter"><option value="all">All 49 rows</option><option value="gain">All improvements</option><option value="trial">Needs proof</option><option value="available">Available</option><option value="E">External table</option><option value="I">Internal table</option><option value="fixed">Needs new input</option></select></label><span id="autoShown"></span></div>'+
    '<div class="autoRow autoHeader"><b>Row</b><b>Quantity</b><b>Starting value</b><b>Best in search</b><b>Status</b></div><div id="autoRows"></div></div>';
  let signature='',snapshot,result,combined,ticket=0;
  const status=t=>{$('autoStatus').textContent=t;};
  function filter(){
    const mode=$('autoFilter').value;
    let n=0;
    for(const a of $('autoRows').children){
      const {kind,key}=a.dataset;
      const show=mode==='all'||mode===kind||mode===key[0]||mode==='gain'&&['trial','available','witness'].includes(kind);
      a.hidden=!show;if(show)n++;
    }
    $('autoShown').textContent=n?n+' rows shown':'No matching rows at these settings';
  }
  $('autoFilter').onchange=filter;
  function draw(){
    const c=result.summary.counts,t=result.target,fn=result.finite;
    status(result.summary.rows+' rows reviewed · '+c.available+' available improvements · '+c.trial+' need proof · '+c.scale+' change only the scale');
    $('autoInsights').innerHTML='<p><b>Twin pairs.</b> The proved lower bound in this test is zero. '+
      (t.bestTrial?'Best trial floor across '+t.nestedTrials+' nested tests: '+value(t.bestTrial.minimum)+' in forecast units.':'All nested tests conflict with the supplied ceiling.')+
      ' A positive trial still needs estimates on arbitrarily large intervals.</p>'+
      '<p><b>Finite sieve.</b> At width 10<sup>'+fn.exponent+'</sup>, the smallest ceiling is '+value(fn.count)+' starts. '+esc(fn.note)+'</p>'+
      '<p>Only the listed directions and ranges were searched. Exact values appear on hover or in the download. The best values can require different assumptions.</p>';
    $('autoRows').innerHTML=result.results.map(row).join('');
    $('autoCascade').hidden=true;$('autoBody').hidden=false;filter();
  }
  $('autoGo').onclick=()=>{
    const id=++ticket;
    $('autoGo').disabled=true;status('Comparing both tables…');
    setTimeout(()=>{
      if(id!==ticket)return;
      try{
        snapshot=read();result=TwinAuto.search(snapshot);combined=null;draw();
      }catch(e){status(e.message);$('autoBody').hidden=true;}
      finally{$('autoGo').disabled=false;}
    },10);
  };
  $('autoCombine').onclick=()=>{
    const out=$('autoCascade');out.hidden=false;
    try{
      combined=TwinAuto.cascade(snapshot,null,result);
      const d=combined;
      if(d.status==='conflict'){out.textContent=d.conflicts.join(' ');return;}
      const layers=d.path.map((p,i)=>'<p><b>Layer '+(i+1)+'</b> '+p.map(z=>'<span>'+(z.fromRows.length?z.fromRows.join(' + ')+' → ':'')+z.id+' '+value(z.from)+' → '+value(z.to)+'</span>').join(' · ')+'</p>').join('');
      out.innerHTML='<h3>What if these inputs were proved together?</h3><p>'+Object.keys(d.assumptions).length+' input changes improved '+d.improved+' rows. After '+d.rounds.length+' update rounds the next search found no further change. Scale-only substitutions are excluded.</p>'+
        d.rounds.map(x=>'<p>'+patchText(x.inputs)+'</p>').join('')+layers+
        '<p><b>Room for rejections at 9× before paying any rejection costs</b> '+value(d.before.roomAtNine)+' → '+value(d.after.roomAtNine)+' in forecast units. This is a separate window diagnostic.</p>'+
        '<p>'+esc(d.missing)+'</p>'+(d.rounds.length?'<button id="autoApply" type="button">Apply as a trial</button>':'');
      if($('autoApply'))$('autoApply').onclick=()=>apply({...d.assumptions});
    }catch(e){out.textContent=e.message;}
  };
  $('autoHide').onclick=()=>{$('autoBody').hidden=true;status('');};
  $('autoExport').onclick=()=>{
    const data=JSON.stringify({sweep:result,combined:combined??TwinAuto.cascade(snapshot,null,result)},null,2);
    const a=document.createElement('a');a.href=URL.createObjectURL(new Blob([data],{type:'application/json'}));a.download='twin-prime-sweep.json';
    a.click();setTimeout(()=>URL.revokeObjectURL(a.href),1000);
  };
  return {refresh(invalid){
    const sig=invalid?'invalid':JSON.stringify(read());
    if(sig===signature)return;
    signature=sig;ticket++;$('autoGo').disabled=invalid;
    if(invalid||!$('autoBody').hidden||result){
      $('autoBody').hidden=true;result=null;combined=null;
      status(invalid?'Correct the highlighted inputs before searching.':'Inputs changed. Search again to compare the new values.');
    }
  }};
};
})();
