import assert from 'node:assert/strict'
import {readFileSync} from 'node:fs'
import C from './clock.js'
import T from './tilt.js'
const [cols,...rows]=readFileSync(new URL('../analysis/clock_cases.csv',import.meta.url),'utf8')
  .trim().split(/\r?\n/).map(s=>s.split(','))
const near=(a,b)=>assert.ok(Math.abs(a-b)<=1e-13+Math.abs(b)*1e-10,a+' vs '+b)
let checked=0
for(const id of Object.keys(C.records))for(const suite of ['fast','mixed'])for(const rule in C.rules){
  const row=rows.find(r=>r[0]===suite&&r[1]===id&&r[2]===rule)
  const a=C.replay(id,suite,rule)
  for(const [k,v] of Object.entries({switch:a.at,s_hat:a.age,z_hat:a.hat,post_speed:a.speed,
    s:a.s,z:a.z,arrival:a.arrival,effort:a.effort,cross:a.cross,fraction:a.fraction,sampled:a.sampled,
    hit:+(a.fraction>=.9),sample_hit:+(a.sampled>=.9)})) near(v,+row[cols.indexOf(k)])
  assert.equal(a.samples.length,305)
  for(let j=0;j<=304;j++){
    const p=j*(C.end/C.count), b=a.state(p), o=T.frame(p)[1][2]
    near(b.outer,o);near(b.inner,.84*o)
    if(p<a.at){assert.equal(b.estimate,null);near(b.speed,C.cap)}
  }
  if(a.age)near(a.state(a.at).estimate.hat,a.hat)
  const t=a.time(a.cross)
  near(a.field(a.cross,a.z),a.fraction+(suite==='mixed' ? .4*(Math.sqrt(Math.PI/(a.s+.1*t))*Math.exp(-(.12**2)/(4*(a.s+.1*t)))-1)/(Math.sqrt(Math.PI/a.s)-1):0))
  checked++
}
assert.equal(checked,24)
console.log('24 schedules match clock_cases.csv, including 305 tip positions per run.')
