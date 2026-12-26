'use strict'
const {PI, cos, sin, sqrt, floor, min, max} = Math
const R=PI/4, rad=PI/180, schemes=[[1,3,6],[3,6,12],[5,12,24],[11,24,48],[23,48,96],[1,48,96],[23,48,1]]
const dot=(a,b)=>a[0]*b[0]+a[1]*b[1]+a[2]*b[2]
const mul=(a,r)=>a.map(x=>x*r)
const moving=(j,v,m,inner,crossed)=>{
  const pitch=(j%2?-1:1)*(v-.5)*PI
  const yaw=(m*v%1)*2*PI, A=[cos(yaw),sin(yaw),0]
  const V=[-A[1]*cos(pitch),A[0]*cos(pitch),sin(pitch)]
  const D=[A,...[sqrt(.75),-sqrt(.75)].map(w=>A.map((a,i)=>-.5*a+w*V[i]))]
  return inner && crossed ? D.map(([x,y,z])=>[z,x,y]) : D
}
const radius=(s,inner)=>R*.84**(2*s-1.5+Number(inner))
function readings([K,m,M],crossed) {
  const records=[]
  for(const inner of [true,false]){
    const j=((inner?1:3)*K-1)/2
    for(let tick=0;tick<=m*M;tick++){
      const v=tick/(m*M), s=(j+v)/(2*K), h=radius(s,inner)
      const D=moving(j,v,m,inner,crossed)
      for(let t=0;t<6;t++){
        const d=mul(D[t%3],t>=3?-1:1)
        records.push({d,s,h,inner,t,i:records.length})
      }
    }
  }
  return records
}
// Three-dimensional search on the unit sphere. The shortest chord also has the smallest angle.
function tree(records,c=0) {
  if(!records.length)return null
  records.sort((x,y)=>x.d[c]-y.d[c])
  const h=records.length>>1, next=(c+1)%3
  return {rec:records[h],c,left:tree(records.slice(0,h),next),right:tree(records.slice(h+1),next)}
}
function closest(node,target){
  let best=Infinity, record
  function walk(n){
    if(!n)return
    const p=n.rec, diff=target[n.c]-p.d[n.c], d2=2*(1-dot(p.d,target))
    if(d2<best-2e-13 || (d2<=best+2e-13 && p.i<record.i)){
      best=d2
      record=p
    }
    walk(diff<0?n.left:n.right)
    if(diff*diff<=best+3e-13)walk(diff<0?n.right:n.left)
  }
  walk(node)
  return {record,degrees:Math.acos(min(1,max(-1,dot(record.d,target))))/rad}
}
function abc(d,h,t){
  const [x,y,z]=mul(d,h)
  return mul([sin(z)+1.2*cos(y),.8*sin(x)+cos(z),1.2*sin(y)+.8*cos(x)], Math.exp(-.1*t))
}
function score(node,[K,m,M]){
  let gap=0,num=0,den=0
  const N=2048
  for(let i=0;i<N+6;i++){
    const z=1-2*(i+.5)/N, theta=PI*(3-sqrt(5))*i, w=sqrt(max(0,1-z*z))
    const d=i<N?[w*cos(theta),w*sin(theta),z]:[0,1,2].map(k=>k===(i-N)%3?(i<N+3?1:-1):0)
    const {record:r,degrees}=closest(node,d)
    gap=max(gap,degrees)
    if(i<N){
      const ref=abc(d,R,.5/K), value=abc(r.d,r.h,r.s/K)
      const err=ref.map((x,i)=>x-value[i])
      den+=dot(ref,ref);num+=dot(err,err)
    }
  }
  return {gap,error:sqrt(num/den),bound:(PI/M+sqrt(3)*PI/(4*m))/rad}
}
if(typeof module!=='undefined')module.exports={schemes,moving,readings,tree,closest,score}
if(typeof document!=='undefined')setup()

function setup(){
  const $=id=>document.getElementById(id)
  const map=$('map'), heat=map.getContext('2d'), globe=$('globe'), g=globe.getContext('2d')
  let crossed=true, scheme, index, image, yaw=-.7, elevation=.32, lon=30, lat=72
  let s=.237, playing=!matchMedia('(prefers-reduced-motion: reduce)').matches, last, drag, animation
  const control=()=>{$('play').textContent=playing?'Pause':'Play'}
  const direction=(a,b)=>[cos(a)*cos(b),sin(a)*cos(b),sin(b)]
  const palette=[[9,19,32],[34,197,199],[255,187,107],[228,59,107]]
  function heatmap(){
    const {width:w,height:h}=map
    image=heat.createImageData(w,h)
    for(let y=0;y<h;y++){
      const b=PI*(.5-(y+.5)/h)
      for(let x=0;x<w;x++){
        const n=direction(2*PI*((x+.5)/w-.5),b)
        const miss=closest(index,n).degrees
        const scaled=3*sqrt(min(1,miss/30))
        const k=min(2,floor(scaled)), f=scaled-k
        const p=4*(y*w+x)
        for(let c=0;c<3;c++)image.data[p+c]=palette[k][c]*(1-f)+palette[k+1][c]*f
        image.data[p+3]=255
      }
    }
  }
  function inspect(){
    heat.putImageData(image,0,0)
    const {width:w,height:h}=map
    heat.strokeStyle='#def7ff44'
    for(let j=1;j<6;j++){
      heat.beginPath()
      heat.moveTo(0,h*j/6);heat.lineTo(w,h*j/6)
      heat.moveTo(w*j/6,0);heat.lineTo(w*j/6,h);heat.stroke()
    }
    const x=(lon+180)*w/360,y=(90-lat)*h/180
    heat.beginPath();heat.arc(x,y,5,0,2*PI)
    heat.strokeStyle='#070b18';heat.lineWidth=4;heat.stroke()
    heat.lineWidth=1.5;heat.strokeStyle='#fff';heat.stroke()
    const {record:r,degrees}=closest(index,direction(lon*rad,lat*rad))
    $('reading').textContent='Lat '+lat.toFixed(1)+'°  ·  Lon '+lon.toFixed(1)+'°  →  '+(r.inner?'Inner':'Outer')+' '+(r.t>=3?'−':'+')+'ABC'[r.t%3]+'  ·  '+degrees.toFixed(2)+'° away'
  }
  function rebuild(){
    scheme=schemes[$('run').selectedIndex]
    $('align').setAttribute('aria-pressed',String(!crossed))
    $('cross').setAttribute('aria-pressed',String(crossed))
    const data=readings(scheme,crossed)
    index=tree(data)
    const {gap,error,bound}=score(index,scheme)
    $('gap').textContent=gap.toFixed(3)+'°'
    $('error').textContent=(error*100).toFixed(3)+'%'
    $('tips').textContent=data.length.toLocaleString('en-US')
    $('bound').textContent=!crossed?'Both polar caps remain out of reach.':
      bound>180?'One spin per sample repeats the same bearing.':'Every direction is within '+(Math.ceil(100*bound)/100).toFixed(2)+'° by geometry.'
    heatmap(); inspect()
    last=undefined
  }
  function draw(){
    const w=globe.clientWidth,h=globe.clientHeight,dpr=window.devicePixelRatio||1
    if(globe.width!==Math.round(w*dpr)||globe.height!==Math.round(h*dpr)){
      globe.width=Math.round(w*dpr);globe.height=Math.round(h*dpr)
    }
    g.setTransform(dpr,0,0,dpr,0,0)
    g.clearRect(0,0,w,h)
    const cx=w/2,cy=h/2,scale=min(w,h)*.35
    function project([x,y,z],r=1){
      const a=x*cos(yaw)+y*sin(yaw), b=y*cos(yaw)-x*sin(yaw)
      return [cx+r*scale*a,cy-r*scale*(z*cos(elevation)+b*sin(elevation)),z*sin(elevation)-b*cos(elevation)]
    }
    function path(points,color,width=1){
      g.beginPath()
      points.forEach(([x,y],i)=>i?g.lineTo(x,y):g.moveTo(x,y))
      g.strokeStyle=color;g.lineWidth=width;g.stroke()
    }
    function disc(p,r,color){
      g.beginPath();g.arc(p[0],p[1],r,0,2*PI);g.fillStyle=color;g.fill()
    }
    const shade=g.createRadialGradient(cx-scale*.4,cy-scale*.4,1,cx,cy,scale)
    shade.addColorStop(0,'#234459');shade.addColorStop(1,'#0b192a')
    disc([cx,cy],scale,shade)
    g.strokeStyle='#456078';g.lineWidth=1;g.stroke()
    for(let j=0;j<6;j++){
      path(Array.from({length:91},(_,k)=>project(direction(j*PI/6,k*PI/45))),'#49708655')
      if(j>0)path(Array.from({length:91},(_,k)=>project(direction(k*PI/45,j*PI/6-PI/2))),'#49708655')
    }
    const [K,m]=scheme, j=min(2*K-1,floor(s*2*K)),v=2*K*s-j
    for(const inner of [false,true]){
      const color=inner?'#ffba75':'#5ce6cc', r=radius(s,inner)/R
      const axis=inner&&crossed?[1,0,0]:[0,0,1]
      g.setLineDash([3,5])
      path([project(axis,-1.15),project(axis,1.15)],color+'88')
      g.setLineDash([])
      const tri=moving(j,v,m,inner,crossed)
      for(let tip=0;tip<3;tip++){
        const a=project(tri[tip],r), b=project(tri[tip],-r)
        const tail=[]
        for(let k=32;k>=0;k--){
          const prev=max(0,2*K*s-k/(96*m)), block=floor(prev)
          tail.push(project(moving(block,prev-block,m,inner,crossed)[tip],radius(prev/(2*K),inner)/R))
        }
        path(tail,color+'77',1.8)
        path([[cx,cy],a],color+(a[2]<0?'80':'ff'),2)
        path([[cx,cy],b],color+'60',1)
        disc(a,8,color+'30');disc(a,4,color);disc(b,2.4,color+'ac')
      }
      const wire=tri.map(d=>project(d,r));path([...wire,wire[0]],color+'80',1.1)
    }
    disc([cx,cy],3.5,'#ffffff')
    const t=project(direction(lon*rad,lat*rad))
    g.beginPath();g.moveTo(t[0]-6,t[1]);g.lineTo(t[0],t[1]-6);g.lineTo(t[0]+6,t[1]);g.lineTo(t[0],t[1]+6)
    g.closePath();g.fillStyle='#b3a0ff';g.fill();g.strokeStyle='#071526';g.stroke()
    $('pass').textContent='Pass '+(j+1)+' / '+2*K+'   ·   Tilt '+((v-.5)*180*(j%2?-1:1)).toFixed(1)+'°'
    $('time').value=s
    $('pct').textContent=(100*s).toFixed(2)+'%'
  }
  function animate(now){
    if(playing&&last!==undefined){
      const [K,m]=scheme
      s=(s+min(100,now-last)/(2400*2*K*m))%1
    }
    last=now
    draw()
    if(playing)animation=requestAnimationFrame(animate)
  }
  function pauseAt(f){
    cancelAnimationFrame(animation);playing=false;control();s=f;draw()
  }
  $('play').onclick=()=>{
    cancelAnimationFrame(animation)
    playing=!playing;control();last=undefined
    if(playing)animation=requestAnimationFrame(animate)
  }
  $('time').oninput=()=>pauseAt(Number($('time').value))
  $('early').onclick=()=>pauseAt(.25)
  $('late').onclick=()=>pauseAt(.75)
  $('rot').onclick=()=>{yaw=-.7;elevation=.32;draw()}
  $('run').onchange=()=>{rebuild();draw()}
  $('align').onclick=()=>{crossed=false;rebuild();draw()}
  $('cross').onclick=()=>{crossed=true;rebuild();draw()}
  globe.onpointerdown=e=>{globe.setPointerCapture(e.pointerId);drag=[e.clientX,e.clientY]}
  globe.onlostpointercapture=()=>{drag=null}
  globe.onpointermove=e=>{
    if(!drag)return
    yaw+=(e.clientX-drag[0])*.01
    elevation=max(-PI/2,min(PI/2,elevation-(e.clientY-drag[1])*.01))
    drag=[e.clientX,e.clientY];draw()
  }
  map.onclick=e=>{
    const rect=map.getBoundingClientRect()
    lon=360*(e.clientX-rect.left)/rect.width-180
    lat=90-180*(e.clientY-rect.top)/rect.height
    inspect();draw()
  }
  for(const c of [globe,map])c.onkeydown=e=>{
    const dir={ArrowUp:[0,1],ArrowDown:[0,-1],ArrowLeft:[-1,0],ArrowRight:[1,0]}[e.key]
    if(!dir)return
    e.preventDefault()
    if(c===globe){
      yaw+=dir[0]*.1;elevation=max(-PI/2,min(PI/2,elevation+dir[1]*.1))
    }else{
      lon=max(-180,min(180,lon+dir[0]));lat=max(-90,min(90,lat+dir[1]));inspect()
    }
    draw()
  }
  window.addEventListener('resize',draw)
  control();rebuild();animate(performance.now())
}
