import assert from 'node:assert/strict'
import './seed-data.js'
import S from './seeds.js'
import {readFileSync} from 'node:fs'
const flights=readFileSync(new URL('../analysis/seed_flights.csv',import.meta.url),'utf8')
  .trim().split(/\r?\n/).slice(1).map(line=>line.split(',').map(Number))

const rows=globalThis.SEED_DATA, all=S.prepare(rows)
const close=(x,y,tol=4e-15)=>assert.ok(Math.abs(x-y)<=tol,x+' vs '+y)
const sourceCounts=[0,0,0],groups=new Map()
assert.equal(all.length,1227)
assert.equal(all[0].step,16)
assert.equal(all.at(-1).step,4996)

for(const [i,e] of all.entries()){
  const row=rows[i]
  assert.equal(row.length,13)
  assert.ok(row.every(Number.isFinite))
  assert.equal(e.id,i+1)
  assert.deepEqual([e.step,e.channel,e.phase,e.J],row.slice(0,4))
  if(i)assert.ok(e.step>=all[i-1].step)
  sourceCounts[e.channel]++
  if(!groups.has(e.step))groups.set(e.step,new Set())
  const channels=groups.get(e.step)
  assert.ok(!channels.has(e.channel))
  channels.add(e.channel)
  const x=.1*Math.cos(e.phase), y=.1*Math.sin(e.phase)
  const raw=[[1,x,y],[x,1,y],[x,y,1]][e.channel]
  assert.deepEqual(flights[i].slice(0,2),[e.step,e.channel])
  e.ray.forEach((v,k)=>close(v,flights[i][k+2]))
  close(Math.hypot(...e.ray),1)
  raw.forEach((v,k)=>close(e.ray[k],v/Math.hypot(...raw)))
  e.vectors.forEach((v,k)=>{
    const z=row.slice(4+3*k,7+3*k)
    if(Math.hypot(...z)<=1e-12)assert.equal(v,null)
    else z.forEach((val,j)=>close(v[j],val/Math.hypot(...z)))
  })
  close(S.distance(e,e.step-1),0)
  close(S.distance(e,e.step),.98)
  // Iterate actual component velocities independently of the closed form.
  const pos=[0,0,0],vel=e.ray.slice()
  for(let tick=e.step;tick<=4996;tick++){
    for(let k=0;k<3;k++){
      vel[k]*=.98
      pos[k]+=vel[k]
    }
    if(tick===e.step||tick===4996||(tick-e.step)%100===0){
      const r=S.distance(e,tick)
      pos.forEach((v,k)=>close(v,r*e.ray[k],1e-12))
    }
  }
}
assert.equal(flights.length,1227)
assert.deepEqual(S.modes.map((_,k)=>all.filter(e=>e.vectors[k]).length),[885,912,557])
assert.equal(S.unit([0,1e-12,0]),null)
assert.deepEqual(sourceCounts,[407,404,416])
assert.equal(groups.size,825)
assert.equal([...groups.values()].filter(g=>g.size===2).length,402)
assert.deepEqual(S.tally(all,S.axes[2]),[0,0,416])
assert.deepEqual(S.tally(all,S.balanced),[0,0,0])
assert.equal(S.outside([.5,0,Math.sqrt(.75)],S.axes[2]),false)
assert.equal(S.outside([0,0,-1],S.axes[2]),true)
assert.equal(S.unit([0,0,0]),null)
console.log('1,227 seed launches, 402 simultaneous pairs, Z directions, drag and both cap counts checked.')
