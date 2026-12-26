// Spatial scans at one instant. All lengths use the fixed outer radius as one unit.
const Sweep = (() => {
  const beta=Math.asin(2/Math.sqrt(15)), turn=2*Math.PI
  // The three vectors have unit norm, pairwise dot product −1/2 and zero sum.
  function frame(H,q,t,tilted) {
    const angle=t*turn, c=Math.cos(angle), s=Math.sin(angle), h=H*q**t
    const b=tilted?beta:0, y=Math.sqrt(3)*Math.cos(b)/2, z=Math.sqrt(3)*Math.sin(b)/2
    return [[1,0,0],[-.5,y,z],[-.5,-y,-z]].map(([a,b,d])=>
      [h*(a*c-b*s),h*(a*s+b*c),h*d])
  }
  function sample(H,q,t,tilted) {
    const [x,y,z]=frame(H,q,t,tilted)[1]
    return {r:Math.hypot(x,y),z}
  }
  // Return both angular speeds and the signed deviation from the shared base.
  function field(pair,r,z) {
    const s=r*r+z*z, E=Math.exp(-s)
    const f=-222867752118994416/206833077323150545,g=50557812962716608/206833077323150545
    const D=Math.exp(-3*s)*(pair==='shells'
      ? s*(1-s)**2*(1-s/.84**2)**2*(1+f*s+g*s*s)
      : 5*z*z*(1-16*s/7+64*s*s/63))
    return {plus:E+D,minus:E-D,delta:D}
  }
  // The same estimator is deliberately tested off its correct inclination.
  // expm1 preserves the small difference of base angular speeds.
  function estimate(pair,H,q,tilted) {
    let plus=0,minus=0
    for(let k=0;k<6;k++) {
      const {r,z}=sample(H,q,k/6,tilted),s=r*r+z*z
      const W=field(pair,r,z), V=field(pair,q*r,q*z)
      const base=Math.exp(-s*q*q)*Math.expm1(-s*(1-q*q))
      const gain=.8/((1-q*q)*r*r)
      plus+=1+gain*(base+W.delta-V.delta)
      minus+=1+gain*(base-W.delta+V.delta)
    }
    return {plus:plus/6,minus:minus/6}
  }
  // Time-dependent periodic shear, odd about the origin. The opposite endpoint
  // gives the negative reading. Pair fixed azimuths before averaging in angle.
  function live(H,T,q=.84){
    let two=0,three=0,paired=0
    for(let k=0;k<6;k++)for(const pin of [1,2]){
      const [x,y,z]=frame(H,q,k/6,true)[pin], r2=x*x+y*y
      const read=(j,delay=j)=>{
        const p=q**j
        return 2*x*Math.sin(p*x)*Math.cos(2*z*p)*Math.exp(-.5*T*(delay+k/6))/(r2*p)
      }
      const a=read(0), b=read(1), c=read(2)
      paired+=(a-read(1,0))/(r2*(1-q*q))
      two+=(a-b)/(r2*(1-q*q))
      three+=(a-2*b+c)/(r2*(1-q*q)**2)
    }
    return [.8*two/12,.8*three/12,.8*paired/12]
  }
  return {beta,frame,sample,field,estimate,live}
})()
if(typeof module!=='undefined') module.exports=Sweep

function mountSweep(){
  const $=id=>document.getElementById(id)
  const names=['A','B','C'],colors=['#f6dda5','#68e4ce','#ffb181']
  const f=x=>x.toFixed(4).replace('-','−')
  let pair='plane',tilted=true,zoom=true,animation=null,previous=null
  const values=()=>[+$('length').value,+$('ratio').value]
  function renderStill() {
    const [H,q]=values()
    const scale=zoom&&H<.72?177/H:177
    const say=(x,y,label,anchor='start')=>
      `<text x="${x}" y="${y}" text-anchor="${anchor}" fill="#c1dadc" font-size="16">${label}</text>`
    const ellipse=(radius,style='')=>
      `<ellipse cx="285" cy="165" rx="${radius*scale}" ry="${radius*scale*.39}" ${style}/>`
    const camera=([x,y,z])=>[285+scale*x,165-scale*(.39*y+Math.sqrt(1-.39**2)*z)]
    const point=p=>camera(p).map(x=>x.toFixed(2)).join(',')
    let guide=''
    const zoomed=scale>177
    const extent=zoomed?H:1
    for(let i=1;i<=4;i++)guide+=ellipse(extent*i/4)
    for(let i=0;i<6;i++){
      const x=extent*Math.cos(Math.PI*i/6),y=extent*Math.sin(Math.PI*i/6)
      guide+=`<path d="M${point([x,y,0])}L${point([-x,-y,0])}"/>`
    }
    guide=`<g stroke="#284956" fill="none">${guide}</g>`
    guide+=ellipse(extent,'fill="none" stroke="#91b4bc" stroke-dasharray="4 5"')
    guide+='<path d="M285 28V301" stroke="#9ac1c4" stroke-dasharray="4 5"/>'+say(285,19,'Z','middle')
    guide+=say(10,25,zoomed?`Zoom ×${(1/H).toFixed(2)}`:'Full scale')
    guide+=say(10,315,zoomed?`Guide ${H.toFixed(2)} · outer rim off screen`:'Outer guide 1.00')
    // Sample the two spiral turns once for this setting.
    const frames=Array.from({length:289},(_,k)=>Sweep.frame(H,q,k/144,tilted))
    let trails=''
    for(const sign of [1,-1]) for(let i=0;i<3;i++){
      const path=frames.map(frame=>point(frame[i].map(x=>x*sign))).join('L')
      trails+=`<path d="M${path}" fill="none" stroke="${colors[i]}" opacity="${sign===1?.49:.22}" stroke-width="1.6"/>`
    }
    for(let k=0;k<12;k++){
      const [x,y]=camera(frames[k*24][1])
      trails+=`<circle cx="${x}" cy="${y}" r="2.7" fill="#68e4ce" stroke="#102d39"/>`
    }
    $('scene').innerHTML=guide+trails+'<g id="frame"></g>'
    const rate=x=>(x>=0?'+':'')+f(x)
    for(const tilt of [false,true]){
      const {plus,minus}=Sweep.estimate(pair,H,q,tilt)
      $(tilt?'tp':'fp').textContent=rate(plus)
      $(tilt?'tm':'fm').textContent=rate(minus)
      $(tilt?'tiltRow':'flatRow').classList.toggle('selected',tilt===tilted)
    }
    $('hv').value=H.toFixed(2)
    $('qv').value=q.toFixed(2)
    $('notice').textContent=tilted?
      H<=.03?'Both estimates approach the exact rates as the pins shrink. This example assumes error-free readings.':
      'Move the starting length to 0.01 to see the two estimates approach opposite rates. At large radii each sample averages over a wider interval.':
      pair==='plane'?'No amount of flat spinning separates this pair. Change the tilt to measure the variation above and below the plane.':
      'Moving off the matched shells can separate these fields. The flat formula still gives the wrong weight to the radial variation.'
    for(const [id,on] of [['plane',pair==='plane'],['shells',pair==='shells'],['tilt',tilted],['flat',!tilted],['zoom',zoom]])
      $(id).setAttribute('aria-pressed',on)
    for(const b of document.querySelectorAll('[data-h]'))b.setAttribute('aria-pressed',+b.dataset.h===H)
    function draw(){
      const t=+$('tau').value, tips=Sweep.frame(H,q,t,tilted)
      let pins=`<path d="M${tips.map(point).join('L')}Z" fill="#70dfce" fill-opacity=".075" stroke="#b1e3e5" stroke-opacity=".55"/>`
      for(const sign of [-1,1]) tips.forEach((p,i)=>{
        const [x,y]=camera(p.map(v=>v*sign)),color=colors[i]
        pins+=`<path d="M285 165 L${x} ${y}" stroke="${color}" stroke-width="2.6" opacity="${sign===1?1:.64}"/>`
        pins+=`<circle cx="${x}" cy="${y}" r="5.2" fill="${sign===1?color:'#102d39'}" stroke="${color}" stroke-width="2"/>`
        if(sign>0){
          const d=Math.hypot(x-285,y-165)
          if(d>15){
            const lx=x+19*(x-285)/d,ly=Math.min(318,Math.max(18,y+19*(y-165)/d+6))
            pins+=`<text x="${lx}" y="${ly}" text-anchor="middle" font-size="17" fill="${color}" stroke="#102d39" stroke-width="4" paint-order="stroke" font-weight="bold">${names[i]}</text>`
          }
        }
      })
      $('frame').innerHTML=pins+'<circle cx="285" cy="165" r="4" fill="white"/>'
      const {r,z}=Sweep.sample(H,q,t,tilted), W=Sweep.field(pair,r,z)
      $('point').value=`r ${f(r)} · |z| ${f(z)}`
      $('turn').value=t.toFixed(3)+' turns'
      $('move').textContent='Length '+f(H*q**t)
      $('wp').value=W.plus.toFixed(7)
      $('wm').value=W.minus.toFixed(7)
      $('difference').textContent=pair==='plane'&&!tilted?'The two speeds are identical at every flat pin.':
        'Speed difference at B and C is '+(2*W.delta).toPrecision(4).replace(/^-/,'−')+'.'
    }
    $('tau').oninput=draw
    draw()
  }
  function pause(){
    if(animation!==null)cancelAnimationFrame(animation)
    animation=null
    previous=null
    $('play').textContent=+$('tau').value===2?'↻ Replay':'▶ Play'
  }
  function step(now){
    const dt=previous===null?0:Math.min(100,now-previous)
    previous=now
    $('tau').value=Math.min(2,+$('tau').value+dt/7000)
    $('tau').oninput()
    if(+$('tau').value>=2)pause()
    else animation=requestAnimationFrame(step)
  }
  $('play').onclick=()=>{
    if(animation!==null)return pause()
    if(+$('tau').value===2)$('tau').value=0
    $('play').textContent='Ⅱ Pause'
    animation=requestAnimationFrame(step)
  }
  $('tau').addEventListener('input',pause)
  $('ratio').oninput=$('length').oninput=renderStill
  for(const id of ['plane','shells'])$(id).onclick=()=>{pair=id;renderStill()}
  for(const id of ['tilt','flat'])$(id).onclick=()=>{tilted=id==='tilt';renderStill()}
  for(const b of document.querySelectorAll('[data-h]'))b.onclick=()=>{$('length').value=b.dataset.h;renderStill()}
  $('zoom').onclick=()=>{zoom=!zoom;renderStill()}
  $('reset').onclick=()=>{
    pair='plane';tilted=true;zoom=true
    $('length').value=.35;$('ratio').value=.84;$('tau').value=.08
    pause();renderStill()
  }
  renderStill()
}
function mountLive(){
  const el=k=>document.getElementById(k)
  const laws={fixed:()=>.001,frozen:()=>0,scaled:h=>h*h}
  let law='scaled'
  const clr=['#ffb181','#68e4ce','#c2b5ff']
  function update(){
    for(const key in laws) el(key).setAttribute('aria-pressed',key===law)
    const n=+el('depth').value
    const H=2**-n,T=laws[law](H)
    const curves=Array.from({length:10},(_,i)=>Sweep.live(2**-i,laws[law](2**-i)))
    const x=i=>68+52*i, y=a=>26+23*(3-Math.log10(Math.max(1e-7,Math.abs(a+.5))))
    el('liveH').value='1 / '+(2**n)
    el('period').textContent=T===0?'Same instant':T.toPrecision(3)+' per turn'
    el('tips').textContent={
      fixed:'A fixed period overwhelms the sequential scans at small radii. Synchronized tips still sample different phases at different times.',
      frozen:'With a frozen snapshot, all three estimates converge. Synchronized pairs overlap the two-turn curve.',
      scaled:'Here the period shrinks with H². At small radii, two turns predict the wrong sign. Three turns remove linear drift.'
    }[law]
    const text=(a,b,label)=>'<text x="'+a+'" y="'+b+'" text-anchor="middle" fill="#c9e1e6" font-size="15">'+label+'</text>'
    let g=''
    for(let i=3;i>=-7;i-=2){
      const top=26+23*(3-i)
      g+=text(32,top+5,'1e'+i)+'<path stroke="#385662" d="M60 '+top+' H544"/>'
    }
    for(const i of [0,3,6,9]) g+=text(x(i),284,i?'1/'+(2**i):'1')
    g+='<path stroke="#e4eee5" stroke-dasharray="3 4" d="M'+x(n)+' 14 V263"/>'
    for(let j=0;j<3;j++){
      const v=curves[n][j]
      el('rate'+j).value=(v>0?'+':'')+v.toFixed(6).replace('-','−')
      g+='<polyline fill="none" stroke-width="2.5" '+(j===2?'stroke-dasharray="5 4" ':'')+'stroke="'+clr[j]+'" points="'+curves.map((w,i)=>x(i)+','+y(w[j])).join(' ')+'"/>'
      curves.forEach((w,i)=>g+='<circle fill="'+clr[j]+'" stroke="#102d39" stroke-width="1.6" r="'+(i===n?6:3.6)+'" cx="'+x(i)+'" cy="'+y(w[j])+'"/>')
    }
    el('chart').innerHTML=g
  }
  el('depth').oninput=update
  for(const key in laws) el(key).onclick=()=>{law=key; update()}
  el('reset').addEventListener('click',()=>{law='scaled';el('depth').value=9;update()})
  update()
}
if(typeof document!=='undefined'){mountSweep();mountLive()}
