// Show one example from the Python policy table. No access to future reports.
(() => {
  'use strict'
  const {R, r, path} = TorusModel
  const {plans, rules} = ScanPolicy
  const {cos, sin, PI} = Math
  const el = id => document.getElementById(id)
  const wrap = a => (a % 1 + 1) % 1
  const signed = a => a > 0 ? '+' + a : '−' + (-a)
  const colors = ['#5ce6cc','#ffba75','#b3a0ff','#f9aaba']
  const xy = (a,q) => [26 + 908*wrap(a), 56 + 412*q]

  function plot(id, plan, trips, masks, loss, j, side){
    const ctx=el(id+'Map').getContext('2d')
    const points=[]
    for(let h=0;h<trips;h++){
      const spin=plan[h]
      for(let i=0;i<13;i++){
        const q=i/12,live=i<masks[h] || i>=masks[h]+loss
        points.push({h,live,xy:xy((j+spin*q)/3,side>0?q:1-q),
          p:path({side,j,spin},.1+.8*q)})
      }
      j=(j+spin+9)%3
      side*=-1
    }
    const live=points.filter(p=>p.live)
    const evaluate = (a,q) => {
      const theta=PI/2+2*PI*a, rho=R+r*sin(PI*q)
      const x=rho*cos(theta), y=rho*sin(theta), z=r*cos(PI*q)
      let d=Infinity
      for(const {p} of live)d=Math.min(d,(x-p[0])**2+(y-p[1])**2+(z-p[2])**2)
      return d
    }
    let err=0,weight=0
    for(let y=0;y<12;y++)for(let x=0;x<24;x++){
      const q=(y+.5)/12,w=R+r*sin(PI*q)
      err+=evaluate((x+.5)/24,q)*w
      weight+=w
    }
    el(id+'Score').textContent=Math.sqrt(err/weight).toFixed(4)
    el(id+'Label').textContent=plan.slice(0,trips).map(signed).join('   →   ')+
      (trips<4?'   ·   Next '+signed(plan[trips]):'   ·   Complete')
    ctx.clearRect(0,0,960,490)
    for(let y=0;y<52;y++)for(let x=0;x<114;x++){
      const t=Math.min(1,Math.sqrt(evaluate((x+.5)/114,(y+.5)/52))/.85)
      ctx.fillStyle='rgb('+[12+180*t*t,35+65*t,63+12*t].map(Math.round).join(',')+')'
      ctx.fillRect(26+908*x/114,56+412*y/52,9,9)
    }
    ctx.font='22px Consolas, monospace'
    ctx.fillStyle='#bbcbdb'
    ctx.strokeStyle='#b6c6d577'
    ctx.lineWidth=2
    for(let k=0;k<=3;k++){
      const x=26+908*k/3
      ctx.fillText('ABCA'[k],x-7,32)
      ctx.beginPath()
      ctx.moveTo(x,56)
      ctx.lineTo(x,468)
      ctx.stroke()
    }
    // Outer half of the torus, cut at A. Duplicate seam symbols at each edge.
    for(const {xy:[x,y],h,live} of points){
      for(const u of x===26?[26,934]:[x]){
        ctx.lineWidth=3
        ctx.beginPath()
        ctx.strokeStyle=live?'#05131a':colors[h]
        if(live){
          ctx.fillStyle=colors[h]
          ctx.arc(u,y,8,0,2*PI)
          ctx.fill()
        }else{
          ctx.moveTo(u-5,y-5)
          ctx.lineTo(u+5,y+5)
          ctx.moveTo(u+5,y-5)
          ctx.lineTo(u-5,y+5)
        }
        ctx.stroke()
      }
    }
  }

  function render(){
    const id=Math.max(1,Math.min(SEED_DATA.length,Math.round(Number(el('birth').value)||1)))
    const [tick,j,phi]=SEED_DATA[id-1],side=j===2||sin(phi)>=0?1:-1
    const n=Number(el('trips').value),loss=Number(el('lost').value)
    const start=Number(el('start').value),law=loss?el('law').value:'shift'
    el('start').disabled=el('law').disabled=loss===0
    const masks=law==='shift'?[start,5,5,3]:[start,start,start,start]
    const {fixed,rule}=rules[law+loss]
    // Padding with zero has no effect on the policy up to and including the next trip.
    const key=[0,1,2].reduce((a,k)=>a*8+(k<n?masks[k]:0),0)
    const plan=plans[rule[key]]
    el('startValue').textContent=loss?start:'—'
    el('tripValue').textContent=n
    el('orig').textContent='Tick '+tick+'  ·  '+(side>0?'Upper ':'Lower ')+'ABC'[j]
    el('summary').textContent=n*(13-loss)+' / '+n*13+' readings received'
    el('actions').innerHTML=plan.map((s,i)=>'<div><small>Trip '+(i+1)+' · '+
      (i<n?'received':i===n?'next':'pending')+'</small><output style="color:'+colors[i]+'">'+
      (i<=n?signed(s*120)+'°':'—')+'</output></div>').join('')
    plot('adaptive',plan,n,masks,loss,j,side)
    plot('fixed',plans[fixed],n,masks,loss,j,side)
  }
  document.querySelectorAll('input,select').forEach(input=>input.addEventListener('input',render))
  el('birth').addEventListener('change',e=>{
    e.target.value=Math.max(1,Math.min(SEED_DATA.length,Math.round(Number(e.target.value)||1)))
    render()
  })
  render()
})()
