'use strict';
const {chromium}=require('playwright');
const assert=require('node:assert/strict');
const {pathToFileURL}=require('node:url');
const path=require('node:path');
const root=process.env.CALC_SITE||pathToFileURL(path.resolve(__dirname,'../docs/index.html')).href;
(async()=>{
 const browser=await chromium.launch({headless:true});
 try {
  for(const width of [1400,390,768,320,1024]){
    const page=await browser.newPage({viewport:{width,height:960}});
    page.setDefaultTimeout(5000);
    const errors=[];
    page.on('pageerror',e=>errors.push(e.stack));
    page.on('response',r=>{if(r.status()>=400)errors.push(r.url());});
    page.on('request',r=>{if(!process.env.CALC_SITE&&!r.url().startsWith('file:'))errors.push(r.url());});
    await page.goto(root);
    const loc=s=>page.locator(s),text=s=>loc(s).innerText(),click=s=>loc(s).click();
    const set=(k,v)=>loc('#trial-'+k).fill(String(v));
    const check=async tag=>{
      const ok=await page.evaluate(()=>({
        overflow:document.documentElement.scrollWidth-innerWidth,
        bad:/NaN|undefined|Infinity|\[object Object\]/.test(document.querySelector('#overview').innerText)
      }));
      assert(ok.overflow<2&&!ok.bad,tag+' '+width+JSON.stringify(ok));
    };
    assert.equal(await loc('[data-bound]:visible').count(),49);
    assert.equal(await loc('[data-slide]:visible').count(),25);
    assert.equal(await text('#target-r'),'0.34716');
    await check('default');
    for (const [mode,L,C,E,gap] of [
      ['prime','1.288202979676815','0.353038660935258','0.007653837892488','0.007788332534977'],
      ['both','1.288597718360015','0.353433399618458','0.008048576575688','0.004235684386177']
    ]){
      await click('[data-paper="'+mode+'"]');
      assert.equal(await loc('#trial-l').inputValue(),L);
      assert.equal(await loc('#trial-a').inputValue(),'3.185136280952299');
      assert.equal(await loc('#trial-c').inputValue(),C);
      assert.ok((await text('#routeInfo')).includes(gap));
      assert.ok((await text('[data-paper="'+mode+'"]')).includes(E));
      assert.equal(await loc('[data-paper][aria-pressed="true"]').count(),1);
      await check('paper '+mode);
      if(process.env.ROUTE_SNAP&&[1400,390].includes(width)&&mode==='both')
        await loc('#paperLab').screenshot({path:path.join(process.env.ROUTE_SNAP,'route'+width+'.png')});
    }
    await click('#resetSheet');

    await set('r','0.3'+'1'.repeat(49));assert.match(await text('#lockCount'),/1 fixed/);
    await set('r','0.40');
    assert.match(await text('#target-m'),/11×/);
    await click('#pin-m');
    assert.match(await text('#target-m'),/10×/);
    assert.match(await text('#target-c'),/0.35853/);
    await click('#pin-l');
    await click('#pin-a');
    assert.match(await text('#verdict'),/conflict/);
    assert.equal(await loc('#useTarget').isDisabled(),true);
    await check('conflict');
    await click('[data-release="m"]');
    assert.match(await text('#target-m'),/11×/);
    await click('#rangeDetails');await click('#reasonDetails');
    assert.match(await text('#intervals'),/Other targets fixed/);
    await check('ranges');
    await click('#useTarget');
    assert.match(await text('#diagnosis'),/arithmetic fits/);
    await click('[data-tab="partners"]');
    assert.match(await text('#resultLabel'),/11/);
    await click('[data-tab=all]');
    assert.equal(await loc('#trial-m').inputValue(),'11');
    await set('m','1');
    assert(await loc('#inputError').isVisible());
    assert.equal(await loc('#useTarget').isDisabled(),true);
    await set('m','10');await set('r','173582255471597859/500000000000000000');
    assert.match(await text('#diagnosis'),/exactly/);
    await set('r','0.34716');
    await click('[data-method=direct]');
    assert.equal(await loc('#trial-r').inputValue(),'');
    assert(await loc('#trial-m').isHidden());
    await set('r','0');
    assert.match(await text('#verdict'),/conflict/);
    assert.match(await text('#diagnosis'),/13.*15/);
    await set('r','0.353237808272697000000000000000');
    assert.match(await text('#verdict'),/conflict/);
    await set('r','0.353237808272696999999999999999');
    assert.match(await text('#diagnosis'),/arithmetic fits/);
    await check('direct');
    await click('[data-method=window]');
    assert.equal(await loc('#trial-r').inputValue(),'0.34716');
    await click('#resetSheet');
    await set('l','1.3');
    assert.match(await text('#value-E22'),/0.364835681/);
    assert.equal(await loc('#bound-E23.moved').count(),1);
    await click('#changedOnly');
    assert.deepEqual(await loc('[data-bound]:visible').evaluateAll(xs=>xs.map(n=>n.dataset.bound)),['E21','E22','E23','I14']);
    assert.equal(await text('#value-I14'),'9×');
    await click('#changedOnly');
    await click('#bound-E20 summary');
    await click('#bound-E20 [data-seek=I14]');
    assert.equal(await loc('#bound-I14').getAttribute('open'),'');
    await loc('#findBound').fill('Brun');
    assert((await loc('[data-bound]:visible').count())>0);
    await click('#resetSheet');
    assert.equal(await loc('[data-bound]:visible').count(),49);
    await page.evaluate(()=>{Object.defineProperty(navigator,'clipboard',{value:{writeText:async t=>window.testLink=t}});});
    if(width===1400||width===320){
      // Both integers can overflow binary64 while their ratio is ordinary.
      // A reduced denominator may also be longer than the input field.
      const xs=['2'.repeat(400)+'1/'+'3'.repeat(401),'.'+'0'.repeat(620)+'1/'+'3'.repeat(600),'9'.repeat(181)+'/1'];
      for(const [i,x] of xs.entries()){
        await set('r',x);
        assert(await loc('#copyTrial').isEnabled());
        await click('#copyTrial');
        const checkLink=await page.evaluate(([x,i])=>{
          const z=TwinScenario.decode(new URL(window.testLink).hash).pins.r;
          return z.cmp(x)===0&&(i!==0||Math.abs(z.num()-2/3)<1e-14)&&
            [...document.querySelectorAll('#budgetPlot i')].every(el=>el.style.height!=='');
        },[x,i]);
        assert(checkLink,'large fraction '+i);
        await check('large fraction '+i);
      }
      await click('#resetSheet');
    }
    await set('r','1/3');await click('[data-scale="13"]');
    await click('#copyTrial');
    const link=await page.evaluate(()=>window.testLink);
    assert(new URL(link).hash.startsWith('#trial='));
    await page.goto(root.split('#')[0]+new URL(link).hash);
    await page.reload();
    assert.equal(await loc('#trial-m').inputValue(),'13');
    assert.equal(await loc('#trial-r').inputValue(),'1/3');
    await click('#resetSheet');
    const times=await page.evaluate(()=>{
      const t=[];
      for(const s of document.querySelectorAll('[data-slide]')) {
        for(const v of [s.max,s.min]){
          const begin=performance.now();
          s.value=v;s.dispatchEvent(new Event('input',{bubbles:true}));
          t.push(performance.now()-begin);
          if(document.documentElement.scrollWidth>innerWidth+1)throw Error('overflow '+s.dataset.slide);
        }
      }
      return t.sort((a,b)=>a-b);
    });
    await check('all slider extremes');
    assert.deepEqual(errors,[]);
    console.log('PASS',width,'49 bounds + target interactions, 50 slider events · p50/p95 ms',times[25].toFixed(1),times[47].toFixed(1));
    await page.close();
  }
 } finally {await browser.close();}
})().catch(e=>{console.error(e);process.exitCode=1});
