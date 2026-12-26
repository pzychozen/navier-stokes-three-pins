// Passive route extension only. Source rows are recorded emissions, not torus transits.
// Research 047 supplies gap locations, winding and gate masks. Re-entry, queues,
// recurring departures and the display clocks below are explicit choices here.
globalThis.TorusModel = (() => {
  'use strict'
  const {PI,cos,sin,sqrt,hypot,abs,atan2,floor,ceil}=Math
  const mod=(x,n)=>((x%n)+n)%n
  const rad=PI/180, gapR=1/sqrt(6), R=2*gapR, r=(.5+Math.SQRT1_2)/3
  const defaults=Object.freeze({lo:1,hi:1227,count:360,spacing:.055,cycles:0,step:1,
    flight:12,mode:'channel',gated:false,period:12,offset:0,native:false})
  function gap(side,j){
    const a=(90+120*mod(j,3))*rad
    return [gapR*cos(a),gapR*sin(a),side*r]
  }
  // Research 047 return-flow.js. The two radial bridges each use 10% of the flight.
  function path({side,j,spin},u){
    if(u<=0)return gap(side,j)
    if(u>=1)return gap(-side,j+spin)
    const q=Math.max(0,Math.min(1,(u-.1)/.8)),a=(90+120*(j+spin*q))*rad
    const rho=gapR+Math.min(1,10*Math.min(u,1-u))*(R-gapR)+r*sin(PI*q)
    return [rho*cos(a),rho*sin(a),side*r*cos(PI*q)]
  }
  function readZ(x,y,z){
    if(![x,y,z].every(Number.isFinite)||abs(z)<=1e-9||hypot(x,y)<=1e-9)return null
    const angle=mod(atan2(y,x)/rad,360)
    return {side:Math.sign(z),j:mod(floor((angle-30+1e-10)/120),3)}
  }
  // Independent 043 contact fits. The breathing gain cancels separately
  // at each end, leaving the same .84 scale in the three support functions.
  function open(theta){
    const t=(1-sqrt(3)*Math.tan(abs(mod(theta+30,60)-30)*rad))/2
    const peak=Math.max(1+Math.SQRT2*hypot(t,1-t),
      1-t+Math.SQRT2*hypot(1,t), t+Math.SQRT2*hypot(1,1-t))
    return (.84*peak-2)/(4*sqrt(3))>1e-12
  }
  function gateMask(time,period=12,offset=0){
    const theta=offset+mod(floor(time),period)*360/period
    return Number(open(theta))+2*Number(open(30-theta))
  }
  // At most two gate states per sampled phase. Repeating a state means
  // subsequent departure times can be read by modular indexing, even on seek.
  function gates(period,offset,flight){
    const masks=Array.from({length:period},(_,t)=>gateMask(t,period,offset))
    const waits=[1,2].map(bit=>{
      const wait=Array(period)
      let next=Infinity
      for(let i=2*period-1;i>=0;i--){
        if(masks[i%period]&bit)next=i
        if(i<period)wait[i]=next-i
      }
      return wait
    })
    function nextOpen(ready,side){
      const tick=ceil(ready)
      return tick+waits[+(side>0)][tick%period]
    }
    const cache=new Map()
    function timetable(first,side){
      if(!Number.isFinite(first))return ()=>Infinity
      const phase=first%period, key=phase+(side>0?period:0)
      if(cache.has(key))return cache.get(key)
      const observed=new Map(), times=[]
      let t=phase
      while(Number.isFinite(t)){
        const state=t%period+(side>0?period:0)
        if(observed.has(state)){
          const begin=observed.get(state), len=times.length-begin
          const duration=t-phase-times[begin]
          const relative=k=>k<times.length?times[k]:
            times[begin+(k-begin)%len]+floor((k-begin)/len)*duration
          cache.set(key,relative)
          return relative
        }
        observed.set(state,times.length)
        times.push(t-phase)
        side=-side
        t=nextOpen(t+flight+2,side)
      }
      const relative=k=>times[k]??Infinity
      cache.set(key,relative)
      return relative
    }
    return {masks,nextOpen,timetable}
  }
  function build(rows,opts={}){
    const p={...defaults,...opts}
    if(![p.lo,p.hi,p.count,p.cycles,p.step,p.period].every(Number.isSafeInteger)
      ||p.period<1||p.count<0||p.cycles<0||![p.flight,p.spacing,p.offset].every(Number.isFinite)
      ||p.flight<=0||p.spacing<0)throw RangeError('Invalid timing or selection')
    const fields={channel:0,combined:4,chiral:7,macro:10}
    if(!Object.hasOwn(fields,p.mode))throw RangeError('Unknown route selector')
    const gate=gates(p.period,p.offset,p.flight)
    const lo=Math.max(p.lo,1),hi=Math.min(p.hi,rows.length)
    const selected=Math.max(0,Math.min(p.count,hi-lo+1)),routes=[]
    let firstTick,prev,rank=-1
    for(let i=0;i<selected;i++){
      const id=selected===1?lo:lo+Math.round(i*(hi-lo)/(selected-1))
      const row=rows[id-1], [tick,channel,phase,J]=row
      if(i===0)firstTick=tick
      if(tick!==prev){prev=tick;rank++}
      const start=p.native?tick-firstTick:rank*p.spacing
      // The 0.1 lane perturbation gives A and B the same sign of dz.
      // A perfectly horizontal ray uses the upper seam by convention.
      const k=fields[p.mode]
      const aim=k?readZ(...row.slice(k,k+3)):
        {side:channel===2||sin(phase)>=0?1:-1,j:channel}
      if(!aim)continue
      const first=p.gated?gate.nextOpen(start+1,aim.side):start+1
      const relative=p.gated?gate.timetable(first,aim.side):n=>n*(p.flight+2)
      const departure=n=>first+relative(n)
      routes.push({id,tick,channel,phase,J,start,...aim,spin:p.step,
        cycles:p.cycles,flight:p.flight,departure,
        finish:p.cycles?departure(p.cycles-1)+p.flight+1:Infinity})
    }
    return {routes,selected,skipped:selected-routes.length,start:0,lastBirth:routes.at(-1)?.start??0,
      period:p.period,masks:gate.masks,gateMask:t=>gate.masks[mod(floor(t),p.period)]}
  }

  // lap is the number of completed external transits. A finite route parks
  // at the center after its last inward leg. No particle is removed.
  function at(route,time){
    const {flight,cycles,start,departure,spin}=route
    let lap=0
    const first=departure(0)
    if(time>=first+flight){
      let lo=1,hi=floor((time-first)/(flight+2))+2
      if(cycles)hi=Math.min(cycles,hi)
      while(lo<hi){
        const mid=ceil((lo+hi)/2)
        if(departure(mid-1)+flight<=time)lo=mid
        else hi=mid-1
      }
      lap=lo
    }
    const side=lap%2?-route.side:route.side,j=mod(route.j+lap*spin,3)
    const arrive=lap?departure(lap-1)+flight:start-1
    const depart=lap&&lap===cycles?Infinity:departure(lap)
    const state={lap,side,j,spin,depart}
    if(time<start)return {...state,status:'pending',p:[0,0,0]}
    if(time>=route.finish)return {...state,status:'returned',p:[0,0,0]}
    if(time<depart){
      const a=Math.min(1,abs(time-(arrive+1)))
      return {...state,status:time<arrive+2?'center':'waiting',p:gap(side,j).map(x=>x*a)}
    }
    const u=(time-depart)/flight
    return {...state,status:'flight',u,p:path(state,u)}
  }
  return {R,r,gapR,gapH:r,defaults,path,gap,readZ,gateMask,build,at}
})()
if(typeof module!=='undefined')module.exports=globalThis.TorusModel
