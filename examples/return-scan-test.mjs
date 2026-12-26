// Offline policy checks and a minimal test of the numerical display with no browser.
import assert from 'node:assert/strict'
import './seed-data.js'
import './torus-model.js'
import './return-scan-data.js'
const {plans,rules}=ScanPolicy
for (const plan of plans){
  assert.equal(plan[0],5)
  assert.deepEqual(plan.map(Math.abs).sort(),[5,5,7,7])
}
for(const [key,{rule}] of Object.entries(rules)){
  assert.equal(rule.length,512)
  // A history of k reports has 8^(3−k) continuations in this representation.
  for(let k=0;k<4;k++){
    const n=8**(3-k)
    for(let i=0;i<512;i++)
      assert.equal(plans[rule[i]][k],plans[rule[i-i%n]][k],key)
  }
}
const controls={birth:26,trips:3,lost:6,start:5,law:'shift'}
const ctx=new Proxy({},{get:()=>()=>{}})
const nodes={}
function get(id){
  return nodes[id]??={value:controls[id],getContext:()=>ctx,
    addEventListener(name,cb){this[name]=cb}}
}
globalThis.document={getElementById:get,querySelectorAll:()=>Object.keys(controls).map(get)}
await import('./return-scan.js')
assert.equal(get('orig').textContent,'Tick 196  ·  Upper A'.replace('Upper',
  Math.sin(SEED_DATA[25][2])>=0?'Upper':'Lower'))
assert.match(get('adaptiveLabel').textContent,/\+5.*\+7.*\+7.*−5/)
get('trips').value=1
get('trips').input()
assert.equal(get('adaptiveScore').textContent,get('fixedScore').textContent)
assert.match(get('adaptiveLabel').textContent,/Next \+7/)
get('start').value=4
get('start').input()
assert.match(get('adaptiveLabel').textContent,/Next −7/)
get('law').value='repeat'
get('trips').value=4
get('trips').input()
assert.ok(+get('adaptiveScore').textContent < +get('fixedScore').textContent)
get('lost').value=0
get('lost').input()
assert.equal(get('adaptiveScore').textContent,get('fixedScore').textContent)
console.log('24 schedules, prefix invariance, clock report and displayed grid scores checked.')
