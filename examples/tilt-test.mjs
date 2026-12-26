import assert from 'node:assert/strict'
import {readFileSync} from 'node:fs'
import T from './tilt.js'
const rows=name=>readFileSync(new URL('../analysis/'+name+'.csv',import.meta.url),'utf8')
  .trim().split(/\r?\n/).slice(1).map(line=>line.split(','))
const near=(n,m)=>assert.ok(Math.abs(n-m)<2e-7+Math.abs(n)*1e-9,n+' vs '+m)
let count=0
for(const [field,time,mode,H,w,l,h,eq,weighted] of rows('tilt')){
  if(field!=='shear')continue
  const v=T.local(+H,mode,time)
  near(v.w,+w);near(v.low,+l);near(v.high,+h);near(v.equal,+eq);near(v.weighted,+weighted)
  count++
}
assert.equal(count,80)
const heat=rows('tilt_heat')
assert.equal(heat.length,9)
for(const [i,, ,lower,,,,,peak,regular,fast] of heat){
  const p=T.heat(+i)
  near(p.initial,+peak);near(p.lower,+lower)
  near(p.regular,+regular);near(p.fast,+fast)
  near(T.frame(p.tau)[1][2],.5)
}
console.log('80 local shear measurements and 9 live layer comparisons match the Python tables.')
