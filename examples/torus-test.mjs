import assert from 'node:assert/strict'
import './seed-data.js'
import './torus-shell.js'
import T from './torus-model.js'
const data=globalThis.SEED_DATA, close=(x,y,tol=1e-11)=>assert.ok(Math.abs(x-y)<tol,x+' vs '+y)
function point(p,q,tol){
  assert.equal(p.length,3)
  p.forEach((x,i)=>close(x,q[i],tol))
}
assert.equal(T,globalThis.TorusModel)
const world=T.build(data,{count:data.length})
assert.equal(world.selected,1227)
assert.equal(world.skipped,0)
assert.equal(new Set(world.routes.map(r=>r.start)).size,825)
close(world.lastBirth,824*.055)
for(const r of world.routes){
  const [tick,ch,phase,J]=data[r.id-1]
  assert.deepEqual([r.tick,r.j,r.channel,r.phase,r.J],[tick,ch,ch,phase,J])
  assert.equal(r.side,Math.sign(ch===2?1:.1*Math.sin(phase)))
}
for(const [mode,n] of Object.entries({combined:606,chiral:630,macro:401})){
  const sim=T.build(data,{count:2000,mode})
  assert.equal(sim.routes.length,n)
  assert.equal(sim.skipped,1227-n)
  for(const r of sim.routes){
    const k={combined:4,chiral:7,macro:10}[mode]
    const [x,y,z]=data[r.id-1].slice(k,k+3)
    assert.equal(Math.sign(z),r.side)
    const scores=[0,1,2].map(j=>{const a=(.5+2*j/3)*Math.PI;return x*Math.cos(a)+y*Math.sin(a)})
    close(scores[r.j],Math.max(...scores),1e-12*Math.max(1,Math.abs(x),Math.abs(y)))
  }
}
assert.equal(T.readZ(1e-9,0,1),null)
assert.equal(T.readZ(1,0,-1e-9),null)
assert.equal(T.readZ(0,NaN,-1),null)
assert.equal(T.build(data).routes.length,360)
assert.equal(T.build(data,{count:0}).routes.length,0)
assert.equal(T.build(data,{lo:10,hi:5}).selected,0)
assert.deepEqual(T.build(data,{lo:20,hi:30,count:3}).routes.map(r=>r.id),[20,25,30])
assert.deepEqual(T.build(data,{lo:26,hi:27}).routes.map(r=>r.start),[0,0])
for(const r of T.build(data,{native:true,lo:20,hi:300}).routes)
  assert.equal(r.start,r.tick-data[19][0])

// Every bridge ends at the centroid of its actual three shell vertices.
const {gaps,points}=globalThis.TORUS_SHELL
for(const [i,indices] of gaps.entries()){
  const centroid=[0,1,2].map(k=>indices.reduce((a,j)=>a+points[j][k],0)/3)
  point(T.gap(i<3?1:-1,i%3),centroid)
}

// Independent vertical-plane and seam checks for both directions of travel.
for(const side of [1,-1])for(const j of [0,1,2])for(const spin of [-4,-1,0,1,5]){
  const route={side,j,spin}
  point(T.path(route,0),T.gap(side,j))
  point(T.path(route,1),T.gap(-side,j+spin))
  for(let i=0;i<=100;i++){
    const u=i/100,[x,y,z]=T.path(route,u),rho=Math.hypot(x,y)
    if(i<10||i>90){
      close(z,(i<10?1:-1)*side*T.r)
      close(rho,T.gapR*(1+Math.min(i,100-i)/10))
    }else{
      close(Math.hypot(rho-T.R,z),T.r)
      const angle=(90+120*(j+spin*((i-10)/80)))*Math.PI/180
      close(x/rho,Math.cos(angle));close(y/rho,Math.sin(angle))
    }
  }
}

// Constant, alternating and completely aliased gates.
assert.deepEqual(T.build(data).masks,[2,1,2,1,2,1,2,1,2,1,2,1])
assert.equal(T.gateMask(0,12,28),0)
assert.equal(T.gateMask(0,12,28.5),1)
assert.equal(T.gateMask(0,12,31.5),1)
assert.equal(T.gateMask(0,12,32),0)
const dark=T.build(data,{gated:true,offset:15})
assert.ok(dark.masks.every(m=>!m))
for(const route of dark.routes){
  const s=T.at(route,1e8)
  assert.equal(s.status,'waiting');assert.equal(s.lap,0)
  point(s.p,T.gap(route.side,route.j))
}
const oneSide=T.build(data,{gated:true,period:6,cycles:3})
for(const route of oneSide.routes){
  const s=T.at(route,1e6)
  assert.equal(s.lap,route.side===1?1:0)
  assert.equal(s.status,'waiting')
}

// Reconstruct departure times by scanning integer ticks, independently
// of the periodic acceleration used by the viewer.
for(const period of [6,11,12,16,31,60,101,240])for(const offset of [0,15,27.5]){
  const sim=T.build(data,{gated:true,period,offset,count:12,flight:3.5})
  for(const route of sim.routes){
    let ready=route.start+1,side=route.side
    for(let lap=0;lap<100;lap++){
      let t=Math.ceil(ready),end=t+period
      while(t<end&&!(sim.gateMask(t)&(side>0?2:1)))t++
      if(t===end){assert.equal(route.departure(lap),Infinity);break}
      assert.equal(route.departure(lap),t)
      const now=T.at(route,t)
      assert.equal(now.lap,lap);assert.equal(now.status,'flight')
      assert.equal(now.side,side)
      assert.equal(T.at(route,t+route.flight).lap,lap+1)
      ready=t+route.flight+2;side=-side
    }
  }
}
for(const gated of [true,false]){
  const sim=T.build(data,{gated,cycles:4,step:-2,count:100,flight:8})
  const zero=[0,0,0]
  for(const r of sim.routes){
    assert.equal(T.at(r,r.start-1).status,'pending')
    point(T.at(r,r.start).p,zero)
    for(let k=0;k<4;k++){
      const begin=r.departure(k),end=begin+r.flight
      const side=k%2?-r.side:r.side, j=r.j+k*r.spin
      point(T.at(r,begin).p,T.gap(side,j))
      point(T.at(r,end).p,T.gap(-side,j+r.spin))
      point(T.at(r,end+1).p,zero)
      for(const t of [r.start,begin,end,end+1,end+2])
        point(T.at(r,t-1e-8).p,T.at(r,t+1e-8).p,5e-8)
    }
    const stop=T.at(r,r.finish)
    assert.equal(stop.lap,4);assert.equal(stop.status,'returned')
    point(stop.p,zero)
  }
  for(let t=0;t<66;t+=.5){
    const totals={pending:0,center:0,waiting:0,flight:0,returned:0}
    for(const r of sim.routes)totals[T.at(r,t).status]++
    assert.equal(Object.values(totals).reduce((a,b)=>a+b)+sim.skipped,sim.selected)
  }
}
const infinite=T.build(data,{gated:true}).routes[0]
assert.equal(T.at(infinite,infinite.departure(1e8)).lap,1e8)
console.log('1,227 source records, Z routing, winding, gate waits, aliased clocks and repeated returns checked.')
await import('./seed-more.js')
const allRuns = [data,...Object.values(globalThis.SEED_MORE)]
assert.equal(allRuns.length,13)
let flights=0
for(const rows of allRuns){
  const sim=T.build(rows,{lo:1,hi:rows.length,count:rows.length,gated:true,native:true,cycles:3})
  assert.equal(sim.routes.length,rows.length)
  for(const r of sim.routes){
    assert.equal(r.start,rows[r.id-1][0]-rows[0][0])
    assert.equal(T.at(r,r.finish).lap,3)
    assert.equal(T.at(r,r.finish).status,'returned')
    flights+=3
  }
}
assert.equal(flights,21078)
console.log('All 7,026 launches completed three gated transits each at period 12.')
await import('./torus-scan.js')
const csv=(await import('node:fs')).readFileSync(new URL('../analysis/torus_spin.csv',import.meta.url),'utf8')
const scan=csv.trim().split(/\r?\n/).slice(1).map(line=>line.split(','))
  .filter(row=>['fixed_rate','matched'].includes(row[0])&&row[7]==='1')
assert.equal(scan.length,18)
assert.deepEqual(globalThis.TORUS_ERROR,scan.map(row=>Number(row[9])))
scan.forEach((row,i)=>assert.equal(+row[6],i<9?256/2**i:32))
