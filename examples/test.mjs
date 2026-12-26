import assert from 'node:assert/strict'
import P from './model.js'
const near=(a,b)=>assert(Math.abs(a-b)<2e-11, a+' versus '+b)
let trials=0
for(const k of [-3,-.4,0,1,2])for(let s=0;s<15;s++)for(const a of [0,.24,.77,1.5]){
 const angle=s*.21
 for(const kind of ['core','rotation','hidden','polynomial']){
  const {G,velocity}=P.field(kind,k),f=P.frame(a,angle)
  const y=P.measure(f,velocity,.2)
  const curl=[G[2][1]-G[1][2],G[0][2]-G[2][0],G[1][0]-G[0][1]]
  const exact=P.measure(f,v=>G.map(row=>P.dot(row,v)),.1)
  near(P.diff(exact.estimate,G)**2,P.dot(curl,curl)-P.dot(f.normal,curl)**2+P.tr(G)**2)
  near(exact.axial,P.dot(f.normal,G.map(row=>P.dot(row,f.normal))))
  if(kind==='rotation')for(const [i,d] of y.samples.entries())near(P.dot(f.pins[i],d.center),0)
  if(kind==='hidden'&&!a)near(P.norm(y.estimate.flat()),0)
  trials++
 }
}
for(const h of [.8,.4,.2,.1,.05,.025]){
 const t=P.study('polynomial',h,.5)
 near(t.big.axial,-1-3*h*h/4-11*h**4/16)
 near(t.corrected[2][2],-1+11*h**4/64)
 near(t.fineError,Math.SQRT2*11*h**4/64)
}
for(let i=1;i<100;i++)assert(P.gain(i/100)>=3)
near(P.gain(.5),3)
assert.throws(()=>P.study('core',1,1),RangeError)
console.log(trials+' reconstructed gradients, six polynomial steps and 99 radius ratios passed.')
