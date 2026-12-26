// Reconstruction of the optional external SeedWorld. No feedback to the source.
// See v40/run_patch39_unified.py and v40/seed_entities.py in TriOcta Lab.
const SeedStudy = (() => {
  const axes=[[1,0,0],[0,1,0],[0,0,1]],balanced=[1,1,1].map(x=>x/Math.sqrt(3))
  const modes=['Z_vec','Z_chiral','Z_macro']
  const dot=(u,v)=>u[0]*v[0]+u[1]*v[1]+u[2]*v[2]
  function unit(v){
    if(!v.every(Number.isFinite))return null
    const m=Math.max(...v.map(Math.abs))
    if(Math.hypot(...v)<=1e-12)return null
    const q=v.map(x=>x/m),scale=Math.hypot(...q)
    return q.map(x=>x/scale)
  }
  function direction(channel,phase){
    const v=[.1*Math.cos(phase),.1*Math.sin(phase)]
    v.splice(channel,0,1)
    return v.map(x=>x/Math.sqrt(1.01))
  }
  function prepare(data){
    return data.map(([step,channel,phase,J,...z],i)=>{
      const ray=direction(channel,phase)
      return {id:i+1,step,channel,phase,J,ray,
        vectors:modes.map((_,k)=>unit(z.slice(3*k,3*k+3)))}
    })
  }
  // Drag acts before position updates. The first update is on the birth tick.
  const radius=updates=>updates>0?49*(1-.98**updates):0
  const distance=(event,step)=>radius(step-event.step+1)
  const outside=(v,n)=>Math.abs(dot(v,n))>Math.sqrt(3)/2
  function tally(events,n){
    const byChannel=axes.map(()=>0)
    for(const e of events)if(outside(e.ray,n))byChannel[e.channel]++
    return byChannel
  }
  return {axes,balanced,modes,dot,unit,direction,prepare,radius,distance,outside,tally}
})()
if(typeof module!=='undefined')module.exports=SeedStudy
