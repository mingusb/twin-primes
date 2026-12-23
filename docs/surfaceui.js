/* A single reading of the joint result, separate from the A-only cards. */
(()=>{
'use strict';
const el=id=>document.getElementById(id);
const proof=(file,title)=>'<a target="_blank" rel="noopener" href="https://github.com/mingusb/twin-primes/blob/main/calculator/'+file+'">'+title+' ↗</a>';
const html=`<div id="surfaceLine" aria-live="polite"></div>
  <details id="surfaceDetails">
    <summary>Inspect all 23 tests <span id="surfaceLabel"></span></summary>
    <div id="surfaceBody"></div>
    <div class="proofLinks">${proof('surface.md','How to read the tests')}${proof('aggregate.md','Combining intervals')}${proof('ChenBridge.lean','Chen comparison')}${proof('chen.md','Sieve calculation')}${proof('Surface.lean','All 22 inequalities')}${proof('JointReach.lean','Every scale')}${proof('ApplySurface.lean','Twin-prime implication')}</div>
  </details>`;
const explain={
  'A':'A survivor count minus A triples',
  'B':'B survivor count minus B triples',
  'Cross':'B survivor count minus A triples',
  'Shared':'A count after removing triples and far products'
};
function name(source){
  if(source.startsWith('Only'))return source;
  const [key,cap]=source.split(' · ');
  const extra=cap&&(!['A','B'].includes(key)||cap[0]!==key)?' · '+cap:'';
  return explain[key]+extra;
}
function paint(z,run,direct,pins,tag,threshold,lower,safe){
  const line=el('surfaceLine'),label=el('surfaceLabel'),body=el('surfaceBody');
  if(!z){
    line.dataset.state='invalid';line.textContent='Check the inputs before interpreting the joint result.';
    label.textContent='';body.textContent='Calculation paused.';return;
  }
  const C=TwinSurface,info=C.inspect(z),fund=C.rejection(run,direct?1:run.s.m,pins.r);
  const {values,...stats}=C.sweep(z);
  const {positive,decisive}=info;
  const title=info.status==='contradiction'?'Joint bounds conflict with E20':
    info.maximum.n?'Both filters · at least '+lower(info.maximum,11)+' times the forecast if proved':'Both filters · zero twins still fit';
  const w=info.forms.filter(f=>f.value==null).length;
  const note=fund.fits==null?'Rejection estimate at precision limit':
    !fund.fixed?(fund.fits?'Rejection estimate missing':'Review the rejection inputs'):
    fund.fits?'Rejection test passes conditionally':'Rejection test fails';
  line.dataset.state=z.status;
  line.innerHTML=`<span><b>${title}</b><small>${note}. The results assume the entered estimates.</small></span>
    <button type="button" id="showTests">View 23 tests ↓</button>`;
  label.textContent=info.status==='contradiction'?'Conflicting inputs':positive.length+
    ' positive filter bound'+(positive.length===1?'':'s')+' · '+w+' awaiting estimates';
  const rows=info.forms.map(g=>{
    const positive=g.value?.cmp(0)>0;
    const unit=g.id<=5?'f':g.id<=12?'s':'w';
    const need=g.source.startsWith('Shared')&&z.values.A.f==null?'Set A far share':
      g.goal==null?'No room':'&lt; '+threshold(g.goal,unit);
    const v=g.value==null?'—':lower(g.value,11);
    return `<tr data-positive="${positive}"><th scope="row">${g.id}</th><td>${g.test}</td><td>${name(g.source)}</td><td data-cell="Cutoff">${need}</td><td data-cell="Bound / M">${v}</td></tr>`;
  }).join('');
  const focus=stats.minimal.map(m=>`<li><b>${m.via.length>1?'Tests':'Test'} ${m.via.join(', ')}</b> uses ${m.needs.map(k=>C.labels[k]).join(', ')}. Removing any listed estimate lets zero back in. Bound ${lower(m.floor,11)} × M.</li>`).join('');
  const why=info.status==='contradiction'?'The full inputs fail the upper bound check. Any smaller sets shown below drop assumptions.':
    decisive.length?'The strongest bound comes from '+(decisive.length===1?'test ':'tests ')+decisive.join(' and ')+'.':
    w===22?'Every supplied count bound is compatible with a population made entirely of two-factor partners whose factors are far apart.':
    'Open “Combine two filters” to see one table meeting all the supplied estimates with zero twins.';
  const unit=direct?'H(x)':'H(y)';
  const verdict=fund.fits==null?'The precision of the strip estimate cannot settle this input.':
    !fund.fits?'These inputs do not meet the sufficient conditions.':
    fund.fixed?'The proposed number passes the arithmetic check. It still requires a proof.':
    'No rejection bound has been supplied.';
  const c=run.keep, raw=run.s.m;
  const rej=fund.fits&&fund.fixed?
    ' The proposed R divided by the multiplier is approximately '+tag(fund.normalizedTrial,10)+'.':'';
  const chen=z.chen;
  const target=info.status==='contradiction'?'Resolve the conflicting inputs first.':
    z.values.A.f==null?'Enter a far share for A to calculate the target.':
    !chen.closeOverGBelow?'A far share of 100% leaves no guaranteed room for a twin.':
    'With the far share entered for A, a twin is guaranteed if the number of close products is strictly below <b>'+
      threshold(chen.closeOverGBelow,'f')+'</b> of G. With the entered close-product cap, it suffices to prove <b>G &gt; '+
      safe(chen.gOverMAbove,8,true)+' × M</b>. These are sufficient targets. Equality can leave zero twins.';
  const trial=info.status==='contradiction'||chen.trialMargin==null?'':chen.trialMargin.cmp(0)>0?
    'The proposed estimate for G would force a positive lower bound. Its margin is <b>'+lower(chen.trialMargin,12)+' × M</b>.':
    'The proposed estimate for G still allows zero twins with these caps.';
  body.innerHTML=`<h3>Which assumptions matter?</h3>
    <p>${why} We checked all ${stats.distinct} distinct subsets of the supplied filter estimates. ${stats.positive} force a positive lower bound, ${stats.allowsZero} allow zero and ${stats.conflict} conflict with E20. All tests concern the same twin pairs. Use the largest valid lower bound.</p>
    ${focus?'<h4>Which estimates are essential?</h4><ul>'+focus+'</ul>':''}
    <h3>Tests 1–22 · count the surviving partners</h3>
    <p>Start with a prime <i>p</i> and remove candidates whose partner <i>p</i> + 2 has a small prime factor. Filter B is stricter than A. A triple has three prime factors. For a product of primes <i>q</i> ≤ <i>r</i>, “far” means <i>q</i><sup>101</sup> &lt; <i>r</i><sup>99</sup>. Both filters keep every twin pair.</p>
    <p>Far share bounds the fraction of the post-triple count made up of far products. Signed share compares two-factor partners with primes and triples. The score assigns −9 to a prime, +3 to a two-factor product and −1 to a triple. A positive value requires evidence on the same intervals at arbitrarily large sizes.</p>
    <table id="surfaceTable"><caption>An estimate below the cutoff makes its test positive. Cutoffs and lower bounds are exact or rounded down. A dash means the estimate is missing. Bounds use the forecast M as the unit.</caption>
    <thead><tr><th>#</th><th>Test</th><th>Inputs</th><th>Cutoff</th><th>Bound / M</th></tr></thead><tbody>${rows}</tbody></table>
    <h3>Test 23 · bound rejections</h3>
    <p>Count retained partners that fail a base 2 or 3 test. ${direct?'Use one cutoff.':'At scale '+raw+', count through '+raw+'y and divide by H(y).'} A sufficient upper estimate R is strictly below <b>${safe(fund.limit,12)} ${unit}</b>. ${verdict}${rej}</p>
    <p>For infinitely many pairs, every fixed multiplier reduces to the same target per forecast unit, <b>${safe(c,12)}</b>. The window test asks for a pair in a particular interval. Its tighter budget serves that extra purpose.</p>
    <p>These 23 checks cover the two filter tables and the cumulative rejection criterion. The other panels track related quantities. A finite check cannot establish infinitude.</p>
    <h3>How many Chen primes would suffice?</h3>
    <p>Count primes <i>p</i> in (X, 2X] for which <i>p</i> + 2 is prime or has exactly two prime factors, both greater than <i>p</i><sup>3/11</sup>. Call that count G. For X ≥ 2,048, filter A keeps every one of them after triples are removed.</p>
    <p id="chenTarget">${target}</p>
    ${trial?'<p id="chenTrial"><b>Unproved trial</b> · Assume G ≥ 0.400547 × M. '+trial+' '+proof('chen.md','See the assumptions')+'</p>':''}
    <p><a href="https://jtnb.centre-mersenne.org/item/10.5802/jtnb.538.pdf#page=20" target="_blank" rel="noopener">Green and Tao, Theorem 6.1 ↗</a> guarantees a positive supply for all sufficiently large X. Its unspecified constant cannot fill in a numerical value for G. This comparison uses an additional population and leaves the 23 tests unchanged.</p>`;
}
globalThis.TwinSurfaceUI={html,paint};
})();
