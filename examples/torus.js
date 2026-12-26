'use strict'
const $=id=>document.getElementById(id), fmt=n=>n.toLocaleString('en-US')
const pool={24:SEED_DATA,...SEED_MORE}, view=new TorusView($('wire'),$('glow'))
const text=(id,value)=>{const x=$(id);if(x.textContent!==String(value))x.textContent=value}
const number=id=>Number($(id).value)
const clamp=(x,l,h)=>Math.min(h,Math.max(l,x))
const integer=(id,l,h)=>Number($(id).value=clamp(Math.round(number(id)||0),l,h))
for(const [id,rows] of Object.entries(pool)){
  $('seed').add(new Option(id+' · '+fmt(rows.length),id))
}
text('engine',view.light.gl?'WebGL 2 · local':'Canvas · local')
let t=14,model,p,maxTime,run=!matchMedia('(prefers-reduced-motion: reduce)').matches,dirty=true
function build(change){
  const rows=pool[number('seed')],n=rows.length
  const all=change==='all'||change==='seed'
  for(const id of ['lo','hi','count']){
    $(id).max=n;$(id).disabled=!n
    if(all)$(id).value=id==='lo'?1:n
  }
  $('all').disabled=!n
  if(change==='lo'&&number('lo')>number('hi'))$('hi').value=$('lo').value
  if(change==='hi'&&number('hi')<number('lo'))$('lo').value=$('hi').value
  const lo=integer('lo',+!!n,n),hi=integer('hi',lo,n)
  const count=integer('count',0,n?hi-lo+1:0)
  $('count').max=n?hi-lo+1:0
  const previous=p
  p={lo,hi,count,spacing:number('cadence')||0,native:$('cadence').value==='native',
    mode:$('mode').value,step:number('step'),flight:number('flight'),cycles:integer('cycles',0,1000),
    gated:!!number('gated'),period:integer('period',1,720),offset:integer('offset',0,359)}
  model=TorusModel.build(rows,p)
  const available=model.routes.length
  text('availability',fmt(available)+' routed · '+fmt(model.skipped)+' skipped')
  text('label','Seed '+$('seed').value+'  /  '+fmt(available)+' paths')
  text('pathInfo',(p.step*120)+'°  ·  '+(Math.abs(p.step)/(2.4*p.flight)).toFixed(3)+' turns / tick')
  text('angle',(p.step>0?'+':'')+p.step*120+'°')
  text('duration',p.flight+(p.flight===1?' tick':' ticks'))
  text('tip',p.cycles?'Each seed stops at the center after '+p.cycles+' transit'+(p.cycles===1?'':'s')+'.':'Zero transits means repeat continuously.')
  $('gateTools').hidden=!p.gated
  text('gateStats','Upper '+model.masks.filter(m=>m&2).length+' · Lower '+model.masks.filter(m=>m&1).length+' / '+p.period)
  text('alias',p.offset===15?'Align 0°':'Try 15°')
  const noWindow=p.gated&&!model.masks.some(Boolean)
  const info=!n?'No emissions in this preparation. Try 24 or 29.':
    !count?'Choose at least one emitted seed.':!available?'No resolved direction in this range. Change the range or choose Channel.':
    noWindow?'No openings sampled. Try phase 0° with 12 ticks per turn.':''
  $('notice').hidden=!info;text('notice',info)
  for(const [i,k] of ['na','nb','nc'].entries())text(k,fmt(model.routes.filter(r=>r.channel===i).length))
  const ends=model.routes.map(r=>r.finish)
  maxTime=ends.length?Math.max(...ends):0
  if(p.native!==previous?.native||change==='seed'||change==='all'||change==='reset')t=p.native?0:14
  if(change==='cycles'||change==='gated'||change==='offset'||change==='period')t=0
  if(Number.isFinite(maxTime)&&t>=maxTime)t=0
  $('play').disabled=!available
  $('time').max=Number.isFinite(maxTime)?Math.max(maxTime,1):Math.max(80,model.lastBirth+6*(p.flight+2),t)
  dirty=true
}
const timeLabel=()=>t<10000?t.toFixed(2):fmt(Math.floor(t))
function paint(){
  const q=view.render(model,t,p,{grid:$('grid').checked,shell:$('shell').checked,tails:$('tails').checked})
  if(!q)return
  const n=model.routes.length-q.pending
  if(n!==q.flight+q.center+q.waiting+q.returned)throw Error('Seed accounting')
  text('born',fmt(n));text('flying',fmt(q.flight));text('central',fmt(q.center));text('waiting',fmt(q.waiting));text('laps',fmt(q.laps))
  text('readout',p.gated?'Upper '+(model.gateMask(t)&2?'open':'shut')+' · Lower '+(model.gateMask(t)&1?'open':'shut'):fmt(q.returned)+' parked')
  text('play',run&&model.routes.length?'Pause':'Play')
  text('stamp',timeLabel())
  if(t>numberMax())$('time').max=t+Math.max(60,6*(p.flight+2))
  $('time').value=t
  dirty=false
}
function numberMax(){return Number($('time').max)}
function camera(mode){
  for(const id of ['orbit','side','top']) $(id).setAttribute('aria-pressed',String(mode===id))
  if(mode!=='free'){
    view.pitch=mode==='side'?0:mode==='top'?Math.PI/2:.52
    view.yaw=mode==='orbit'?.38:0
    view.zoom=1;$('rotate').checked=false
  }
  dirty=true
}
for(const id of ['orbit','top','side'])$(id).onclick=()=>camera(id)
$('reset').onclick=()=>camera('orbit')
$('play').onclick=()=>{if(!run&&t>=maxTime)t=0;run=!run;dirty=true}
$('back').onclick=()=>{t=0;dirty=true}
$('time').oninput=()=>{t=number('time');run=false;dirty=true}
$('alias').onclick=()=>{$('offset').value=number('offset')===15?0:15;build('offset')}
$('all').onclick=()=>build('all')
for(const id of ['seed','count','lo','hi','mode','cadence','cycles','gated','period','offset'])$(id).onchange=()=>build(id)
for(const id of ['step','flight'])$(id).oninput=()=>build(id)
for(const id of ['grid','tails','shell','rotate'])$(id).onchange=()=>{dirty=true}
$('defaults').onclick=()=>{
  for(const [key,x] of Object.entries({seed:24,count:360,lo:1,hi:1227,mode:'channel',cadence:'.055',
      cycles:0,step:2,flight:12,gated:0,period:12,offset:0,speed:1}))$(key).value=x
  for(const id of ['grid','tails','shell'])$(id).checked=true
  camera('orbit');build('reset')
}
const layer=$('glow')
let drag=null
layer.onpointerdown=e=>{layer.setPointerCapture(e.pointerId);drag=[e.clientX,e.clientY];$('rotate').checked=false}
function adjust(dx,dy){
  view.yaw+=dx;view.pitch=clamp(view.pitch+dy,-Math.PI/2,Math.PI/2);camera('free')
}
layer.onpointermove=e=>{
  if(!drag)return
  adjust((e.clientX-drag[0])*.007,(e.clientY-drag[1])*.007);drag=[e.clientX,e.clientY]
}
layer.onlostpointercapture=()=>{drag=null}
layer.addEventListener('wheel',e=>{e.preventDefault();view.zoom=clamp(view.zoom*Math.exp(-e.deltaY*.001),.45,3.5);dirty=true},{passive:false})
layer.onkeydown=e=>{
  if(e.key===' '){e.preventDefault();$('play').click()}
  if(!e.key.startsWith('Arrow'))return
  e.preventDefault()
  adjust(e.key==='ArrowRight'?.11:e.key==='ArrowLeft'?-.11:0,e.key==='ArrowUp'?.11:e.key==='ArrowDown'?-.11:0)
}
$('download').onclick=()=>{
  const csv=['seed,id,source_tick,channel,phase,J_eff,route_time,status,side,gap,transits,x,y,z,mode,step120,flight_ticks,gate,period,offset,cycles,start']
  for(const route of model.routes){
    const s=TorusModel.at(route,t)
    csv.push([number('seed'),route.id,route.tick,'ABC'[route.channel],route.phase,route.J,t,s.status,s.side,'ABC'[s.j],s.lap,...s.p,p.mode,p.step,p.flight,+p.gated,p.period,p.offset,p.cycles,route.start].join(','))
  }
  const a=document.createElement('a')
  a.href=URL.createObjectURL(new Blob([csv.join('\n')+'\n'],{type:'text/csv'}))
  a.download='seed-'+number('seed')+'-torus-'+t.toFixed(2)+'.csv'
  a.click();setTimeout(()=>URL.revokeObjectURL(a.href),3000)
}
new ResizeObserver(()=>{dirty=true}).observe($('space'))
let prev=performance.now()
function animate(now){
  const dt=Math.max(0,Math.min(.1,(now-prev)/1000))
  prev=now
  if(run&&model.routes.length){
    t+=dt*number('speed')*2
    if(t>=maxTime){t=maxTime;run=false}
    dirty=true
  }
  if($('rotate').checked)adjust(dt*.13,0)
  if(dirty)paint()
  requestAnimationFrame(animate)
}
build('first');paint();requestAnimationFrame(animate)
function drawScan(){
  const ix=number('sweep'),omega=2**ix
  text('omega',omega+(omega===1?' turn':' turns')+' / time unit')
  for(const [mode,k] of [['fixed',0],['fast',1]]){
    const n=k?32:256/omega
    text(mode+'Err',(100*TORUS_ERROR[ix+k*9]).toFixed(2)+'% error')
    text(mode+'Count',fmt(n*8+1)+' readings · '+n+(n===1?' bearing':' bearings'))
    const c=$(mode+'Wheel').getContext('2d')
    c.clearRect(0,0,220,220)
    for(const r of [46,83,99]){
      c.strokeStyle='#344f64';c.lineWidth=2;c.beginPath();c.arc(110,110,r,0,Math.PI*2);c.stroke()
    }
    c.fillStyle=k?'#5ce6cc':'#ffba75'
    for(let j=0;j<n;j++){
      const angle=j*2*Math.PI/n
      c.beginPath();c.arc(110+83*Math.sin(angle),110-83*Math.cos(angle),n>64?2.5:6,0,Math.PI*2);c.fill()
    }
    c.font='bold 32px Consolas, monospace';c.textAlign='center';c.fillText(String(n),110,121)
  }
}
$('sweep').oninput=drawScan;drawScan()
