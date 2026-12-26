import assert from 'node:assert/strict'
import { readFileSync } from 'node:fs'
import D from './dual-sweep.js'
const rows=readFileSync(new URL('../analysis/dual_sweep.csv',import.meta.url),'utf8')
  .trim().split(/\r?\n/).slice(1).map(line=>line.split(','))
let checked=0
for(const [i,scheme] of D.schemes.entries()){
  for(const crossed of [false,true]){
    const row=rows.find(r=>r[0]===(crossed?'crossed':'aligned')&&r.slice(1,4).join(',')===scheme.join(',')&&+r[4]===1)
    const records=D.readings(scheme,crossed)
    assert.equal(records.length,+row[8])
    const index=D.tree(records)
    const {gap,error,bound}=D.score(index,scheme)
    assert.ok(Math.abs(gap-row[9])<1e-6,[i,gap,row[9]])
    assert.ok(Math.abs(error-row[10])<1e-7,[i,error,row[10]])
    if(crossed)assert.ok(gap<=bound+1e-7)
    for(let k=0;k<10;k++){
      const dir=records[Math.floor(k*records.length/10)].d
      assert.ok(D.closest(index,dir).degrees<2e-6)
    }
    checked++
  }
}
assert.equal(checked,14)
console.log('Dual clock viewer matches 14 independent Python scans.')
