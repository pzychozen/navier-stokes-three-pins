// Cylindrical coordinates (r, theta, z). The angular velocity is d theta / dt.
const Flow = (() => {
  function core(t, spin) {
    if(t<0 || t>=1) throw RangeError('The affine example requires 0 ≤ t < 1.')
    const d=1-t
    return {a:.5/d, omega:spin/d, radius:Math.sqrt(d), height:1/d,
            angle:-spin*Math.log1p(-t)}
  }
  function point([r,phi,z],t,spin) {
    const c=core(t,spin)
    return [r*c.radius,phi+c.angle,z*c.height]
  }
  function local(r,z,L,a,w) {
    const p=(r/L)**2, q=(z/L)**2, E=Math.exp(-p-q)
    return {ur:-a*r*(1-2*q)*E, uz:2*a*z*(1-p)*E, omega:w*E,
            psi:a*r*r*z*E}
  }
  // Flux through the disk of radius b at fixed height z, normal in +z.
  function flux(b,z,L,a) {return 2*Math.PI*local(b,z,L,a,0).psi}
  // Azimuthal force per unit mass required at the stagnation ring of
  // the meridional section. This is for a time-independent snapshot.
  function residual(L,nu,w) {return 4*nu*w*Math.exp(-1.5)/L}

  // Integrate the frozen local velocity only. Pressure and velocity are
  // never advanced. A step stores [radius, polar angle, height].
  function orbit(initial,L,a,w,step,count) {
    const F=([r,,z])=>{const {ur,uz,omega}=local(r,z,L,a,w);return [ur,omega,uz]}
    const move=(x,k,h)=>x.map((v,i)=>v+h*k[i])
    const list=[initial]
    for(let j=0;j<count;j++) {
      const x=list[j], k1=F(x), k2=F(move(x,k1,step/2))
      const k3=F(move(x,k2,step/2)), k4=F(move(x,k3,step))
      list.push(x.map((v,i)=>v+step*(k1[i]+2*k2[i]+2*k3[i]+k4[i])/6))
    }
    return list
  }
  // The logarithm of psi in each open half-section is strictly concave.
  // March from its unique maximum along each ray to the requested level.
  function contour(fraction,count=192) {
    if(!(fraction>0 && fraction<1)) throw RangeError('Choose an interior level.')
    const c=Math.SQRT1_2
    const level=fraction*local(1,c,1,1,0).psi
    return Array.from({length:count+1},(_,j)=>{
      const t=-2*Math.PI*j/count, dx=Math.cos(t), dz=Math.sin(t)
      let lo=0,hi=1
      const inside=d=>1+d*dx>0 && c+d*dz>0 &&
        local(1+d*dx,c+d*dz,1,1,0).psi>level
      while(inside(hi)) hi*=2
      for(let k=0;k<44;k++){
        const m=(lo+hi)/2
        if(inside(m))lo=m
        else hi=m
      }
      return [1+lo*dx,0,c+lo*dz]
    })
  }
  return {core,point,local,flux,residual,orbit,contour}
})()
if(typeof module!=='undefined')module.exports=Flow
