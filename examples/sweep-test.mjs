import assert from 'node:assert/strict'
import F from './sweep.js'
const near=(a,b,tol=1e-12)=>assert.ok(Math.abs(a-b)<tol,a+' vs '+b)
const dot=(p,v)=>p.reduce((s,x,i)=>s+x*v[i],0)

near(F.beta*180/Math.PI,31.09093035767303)
for(const tilt of [false,true]) for(const H of [.01,.35,.84,1]) for(const q of [.35,.5,.84,.96]){
  for(let k=0;k<=36;k++){
    const t=k/36,h=H*q**t
    const frame=F.frame(H,q,t,tilt),second=F.frame(H,q,t+1,tilt)
    for(let i=0;i<3;i++){
      near(frame[0][i]+frame[1][i]+frame[2][i],0)
      near(dot(frame[i],frame[i]),h*h)
      near(dot(frame[i],frame[(i+1)%3]),-h*h/2)
      frame[i].forEach((x,j)=>near(second[i][j],q*x))
    }
    const {r,z}=F.sample(H,q,t,tilt)
    near(r*r+z*z,h*h)
    near(z,tilt?r/2:0)
    near(frame[0][2],0)
    near(frame[2][2],-z)
    near(Math.hypot(frame[2][0],frame[2][1]),r)
    for(const pair of ['shells','plane']){
      const W=F.field(pair,r,z)
      near(W.plus+W.minus,2*Math.exp(-h*h))
      near(W.plus-W.minus,2*W.delta)
      near(W.plus,F.field(pair,r,-z).plus)
      if(pair==='plane'&&!tilt)assert.equal(W.plus,W.minus)
    }
  }
  for(const pair of ['shells','plane']){
    const estimate=F.estimate(pair,H,q,tilt)
    for(const key of ['plus','minus']){
      let total=0
      for(let k=0;k<6;k++){
        const p=F.sample(H,q,k/6,tilt),v=F.sample(H,q,1+k/6,tilt)
        const diff=F.field(pair,p.r,p.z)[key]-F.field(pair,v.r,v.z)[key]
        total+=1+.8*diff/(p.r**2-v.r**2)
      }
      near(estimate[key],total/6,1e-9)
    }
    if(pair==='plane'&&!tilt)assert.equal(estimate.plus,estimate.minus)
  }
}
for(const h of [0,.84,1])near(F.field('shells',h,0).delta,0)
for(const pair of ['shells','plane']){
  const exact=F.estimate(pair,1e-5,.84,true)
  near(exact.plus,1,1e-8)
  near(exact.minus,-1,1e-8)
  const flat=F.estimate(pair,1e-5,.84,false)
  near(flat.plus,pair==='plane'?.2:1,1e-8)
  near(flat.minus,pair==='plane'?.2:-.6,1e-8)
  const small=F.estimate(pair,.01,.84,true)
  console.log(pair,'H=.01, q=.84, tilted',small)
}
console.log('Rigid frame, return azimuth, sample heights, paired estimates and small-scale limits passed.')
near(F.live(1/512,0)[0],-.49999960948,2e-8)
near(F.live(1/512,.001)[1],.38644068953,2e-8)
near(F.live(1/512,1/512**2)[0],1.49493010248,2e-8)
near(F.live(1/512,1/512**2)[1],-.49999054797,2e-8)
console.log('Live, frozen and fixed-period shear controls passed.')
near(F.live(1/512,1/512**2)[2],-.49999917646,2e-8)
for(const H of [.5,.125,.01]) near(F.live(H,0)[0],F.live(H,0)[2])
console.log('Simultaneous paired-frame control passed.')
