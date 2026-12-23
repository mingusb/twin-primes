'use strict';
// Both browser and command-line tests use the input tables checked by Lean.
// Keep the field order of Calculator.Surface.Input and surface form numbers.
const assert=require('node:assert/strict');
const src=require('node:fs').readFileSync(require('node:path').join(__dirname,'Independence.lean'),'utf8');
const rows=src.split('private def cases22')[1].split('private def sample')[0]
  .split('\n').filter(line=>line.trim().startsWith('⟨⟨'));
assert.equal(rows.length,22);
module.exports=rows.map((line,i)=>{
  const a=line.match(/-?\d+/g);
  assert.equal(a.length,11);
  const [h,d,f,s,w,H,D,F,S,W,n]=a;
  return {id:i+1,A:{h,d,f,s,w,n},B:{h:H,d:D,f:F,s:S,w:W}};
});
