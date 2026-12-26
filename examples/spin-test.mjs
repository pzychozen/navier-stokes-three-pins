import assert from 'node:assert/strict'
import F from './spin.js'
const near=(x,y,tol=1e-10)=>assert.ok(Math.abs(x-y)<tol,x+' vs '+y)
const d=(f,x,h=1e-5)=>(f(x+h)-f(x-h))/(2*h)
const d2=(f,x,h=1e-4)=>(f(x+h)+f(x-h)-2*f(x))/(h*h)
for(const w of [-1.5,0,2])for(const t of [.01,.45,.78,.88]){
  const c=F.core(t,w)
  near(c.radius**2*c.height,1)
  near(c.omega*c.radius**2,w)
  const path=t=>F.point([.84,.5,-.18],t,w)
  const [r,,z]=path(t)
  for(const [i,v] of [-c.a*r,c.omega,2*c.a*z].entries())
    near(d(t=>path(t)[i],t,1e-6),v,1e-7)
}
assert.throws(()=>F.core(1,2),RangeError)
for(const f of [.06,.18,.4,.7,.95])
  for(const [r,,z] of F.contour(f))near(F.local(r,z,1,1,0).psi,f*F.local(1,Math.SQRT1_2,1,1,0).psi)
for(const L of [.7,1,1.25])for(const a of [-1,1])for(const w of [-2,0,1.3]){
  const g=(r,z)=>F.local(r,z,L,a,w)
  const r=L,z=L*Math.SQRT1_2,nu=.05
  const theta=(r,z)=>r*g(r,z).omega
  near(g(r,z).ur,0)
  near(g(r,z).uz,0)
  const lap=d2(x=>theta(x,z),r)+d(x=>theta(x,z),r)/r+d2(y=>theta(r,y),z)-theta(r,z)/r**2
  near(F.residual(L,nu,w),-nu*lap,1e-7)
  for(const h of [-1,.2,.7])for(const b of [.25,.84,1,2]){
    near(d(x=>x*g(x,h).ur,b)/b+d(y=>g(b,y).uz,h),0,2e-8)
    near(d(x=>F.flux(x,h,L,a),b),2*Math.PI*b*g(b,h).uz,2e-8)
    near(F.flux(12*L,h,L,a),0)
  }
  const orbit=F.orbit([.54*L,0,.58*L],L,a,w,.02,2400)
  const ps=([r,,z])=>g(r,z).psi
  for(const x of orbit)near(ps(x),ps(orbit[0]),1e-8)
}
console.log('Spin, volume, displacement, contours, flux, divergence, ring force and streamline checks passed.')
