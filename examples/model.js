// All vectors are columns. Gradients are arrays of rows.
const ThreePins = (() => {
  const ids=[0,1,2], map=f=>ids.map(f), matrix=f=>map(i=>map(j=>f(i,j)))
  const dot=(a,b)=>a.reduce((s,x,i)=>s+x*b[i],0)
  const sub=(a,b)=>a.map((x,i)=>x-b[i]), mul=(v,a)=>v.map(x=>x*a)
  const norm=v=>Math.hypot(...v), diff=(a,b)=>norm(sub(a.flat(),b.flat()))
  const tr=G=>G[0][0]+G[1][1]+G[2][2]
  const gain=r=>1/(r*(1-r))-1

  function frame(tilt,angle){
    const normal=[Math.sin(tilt),0,Math.cos(tilt)],e=[Math.cos(tilt),0,-Math.sin(tilt)]
    const pins=map(j=>{
      const t=angle+2*Math.PI*j/3
      return map(i=>e[i]*Math.cos(t)+(i===1?Math.sin(t):0))
    })
    return {normal,pins}
  }

  function field(kind,w){
    const k=kind==='rotation'?w:kind==='hidden'?0:w
    const a=kind==='core'?.6:0
    const G=kind==='polynomial'?[[1,-k,0],[k,0,0],[0,0,-1]]:
      kind==='hidden'?[[0,0,1],[0,0,-.4],[0,0,0]]:[[-a,-k,0],[k,-a,0],[0,0,2*a]]
    const velocity=kind==='polynomial'?([x,y,z])=>
      [x+x**3+x**5-k*y,k*x,-(1+3*x*x+5*x**4)*z]:v=>G.map(row=>dot(row,v))
    return {G,velocity}
  }
  function measure({pins,normal:n},velocity,h){
    if(!(h>0))throw RangeError('Positive radius required')
    const u0=velocity([0,0,0])
    const samples=pins.map(p=>{
      const pos=velocity(mul(p,h)),neg=velocity(mul(p,-h))
      const right=mul(sub(pos,u0),1/h),opposite=mul(sub(neg,u0),1/h)
      return {pos,neg,right,opposite,center:mul(sub(pos,neg),.5/h)}
    })
    const H=matrix((i,j)=>2/3*ids.reduce((s,k)=>s+samples[k].center[i]*pins[k][j],0))
    const v=map(i=>dot(map(j=>H[j][i]),n)-tr(H)*n[i])
    return {samples,H,estimate:matrix((i,j)=>H[i][j]+v[i]*n[j]),axial:-tr(H)}
  }
  function study(kind,h,r,w=1,tilt=0,angle=0){
    if(!(r>0&&r<1))throw RangeError('Inner radius must lie strictly between zero and the outer radius')
    const {G,velocity}=field(kind,w), f=frame(tilt,angle)
    const big=measure(f,velocity,h),small=measure(f,velocity,r*h)
    const corrected=matrix((i,j)=>(small.estimate[i][j]-r*r*big.estimate[i][j])/(1-r*r))
    return {G,f,big,small,corrected,error:diff(big.estimate,G),fineError:diff(corrected,G),gain:gain(r)}
  }
  return {dot,norm,diff,mul,tr,gain,field,frame,measure,study}
})()
if(typeof module!=='undefined') module.exports=ThreePins
