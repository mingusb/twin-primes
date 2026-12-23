#!/usr/bin/env node
/* Which input changes are indispensable for each improvement in a
   combined sweep? Evaluate every subset of the proposed changes.
   Scope: the proposed endpoints and the original inputs, no global
   or mathematical optimality assertion. No rounded comparison. */
'use strict';
const fs = require('node:fs');
const path = require('node:path');
const assert = require('node:assert/strict');
require('./grid.cjs');
require('../docs/autosweep.js');

function audit(request = {}) {
  const c = TwinAuto.cascade(request);
  assert.equal(c.status, 'stable');
  const entries = Object.entries(c.assumptions);
  const ids = c.path.flat().filter(x => x.better).map(x => x.id);
  const original = TwinScenario.evaluate(request).r;
  const target = TwinScenario.evaluate(c.scenario).r;
  const number = (id,r) => Twin.q(TwinAuto.metric(id,r));
  const results = ids.map(id => ({
    id, original:String(number(id,original)), projected:String(number(id,target)),
    betterWhen:TwinAuto.profiles[id].dir>0?'larger':'smaller',
    minimal:[], successfulSubsets:0
  }));
  let visited=0;
  const bySize=Array.from({length:entries.length+1},()=>[]);
  function pick(left,chosen) {
    if(left===entries.length) {bySize[chosen.length].push(chosen);return;}
    pick(left+1,chosen);
    pick(left+1,[...chosen,entries[left]]);
  }
  pick(0,[]);
  for (const subset of bySize.flat()) {
    const patch=Object.fromEntries(subset);
    const r=TwinScenario.evaluate({...request,inputs:{...request.inputs,...patch}}).r;
    visited++;
    for(const z of results) {
      if(number(z.id,r).cmp(Twin.q(z.projected))*TwinAuto.profiles[z.id].dir<0) continue;
      z.successfulSubsets++;
      if(!z.minimal.some(m=>m.every(k=>Object.hasOwn(patch,k))))z.minimal.push(Object.keys(patch));
    }
  }
  assert.equal(visited,2**entries.length);
  for(const z of results) {
    assert(z.minimal.length && z.minimal.every(m=>m.length));
    assert(Twin.q(z.projected).cmp(Twin.q(z.original))*TwinAuto.profiles[z.id].dir>0);
  }
  const earlier=new Set(JSON.parse(fs.readFileSync(path.join(__dirname,'../paper/claims.json'))).map(x=>x.id));
  return {
    status:'conditional',
    scope:'Each input takes either its baseline or its proposed value. A successful subset reaches or exceeds the combined projection in the desired direction. The test checks calculator arithmetic, not mathematical realizability.',
    visited, assumptions:c.assumptions, projections:results.length,
    overlaps:ids.filter(id=>earlier.has(id)),additional:ids.filter(id=>!earlier.has(id)),
    results, provedFloor:c.provedFloor.exact
  };
}

if(require.main===module) {
  assert.throws(()=>TwinScenario.evaluate({inputs:{width:0}}), /fixed decimal/);
  assert.throws(()=>Twin.run({width:0}), /fixed decimal/);
  const out=audit();
  const receipt=path.join(__dirname,'requirements.json');
  const data=JSON.stringify(out,null,2)+'\n';
  if(process.argv[2]==='--write')fs.writeFileSync(receipt,data);
  else assert.equal(data,fs.readFileSync(receipt,'utf8'));
  console.log(out.visited,'subsets,',out.projections,'conditional values,',out.overlaps.length,'overlaps,',out.additional.length,'additional rows');
}
module.exports={audit};
