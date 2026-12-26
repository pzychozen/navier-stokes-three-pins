// Projection in world coordinates. The physics and gate ledger never use screen positions.
'use strict'
class SeedLight {
  constructor(canvas) {
    this.canvas = canvas
    const gl = canvas.getContext('webgl2', {alpha:true,premultipliedAlpha:true,antialias:false})
    this.buf = new Float32Array(200000*7)
    this.gl = gl
    if(!gl){ this.ctx=canvas.getContext('2d'); return }
    const program=gl.createProgram()
    function attach(type, code){
      const sh=gl.createShader(type)
      gl.shaderSource(sh,code)
      gl.compileShader(sh)
      if(!gl.getShaderParameter(sh,gl.COMPILE_STATUS)) throw Error(gl.getShaderInfoLog(sh))
      gl.attachShader(program,sh)
    }
    attach(gl.VERTEX_SHADER,'#version 300 es\n'+
      'in vec3 point; in vec4 colour; uniform vec3 scale; out vec4 tint;'+
      'void main(){gl_Position=vec4(point.x*scale.x-1.,1.-point.y*scale.y,0.,1.);gl_PointSize=point.z*scale.z;tint=colour;}')
    attach(gl.FRAGMENT_SHADER,'#version 300 es\n'+
      'precision mediump float; in vec4 tint; out vec4 frag; void main(){'+
      'vec2 p=gl_PointCoord*2.-1.;float d=dot(p,p);if(d>1.)discard;'+
      'float a=tint.a*(.17*exp(-4.*d)+.83*exp(-39.*d));frag=vec4(tint.rgb*a,a);}')
    gl.linkProgram(program)
    if(!gl.getProgramParameter(program,gl.LINK_STATUS))throw Error(gl.getProgramInfoLog(program))
    gl.useProgram(program)
    gl.bindBuffer(gl.ARRAY_BUFFER,gl.createBuffer())
    for(const [name,k,offset] of [['point',3,0],['colour',4,12]]){
      const i=gl.getAttribLocation(program,name)
      gl.enableVertexAttribArray(i)
      gl.vertexAttribPointer(i,k,gl.FLOAT,false,28,offset)
    }
    this.scale=gl.getUniformLocation(program,'scale')
    gl.enable(gl.BLEND)
    gl.blendFunc(gl.ONE,gl.ONE_MINUS_SRC_ALPHA)
  }
  begin(w,h,dpi){
    this.n=0
    const gl=this.gl
    if(gl){
      gl.viewport(0,0,this.canvas.width,this.canvas.height)
      gl.uniform3f(this.scale,2/w,2/h,dpi)
      gl.clearColor(0,0,0,0)
      gl.clear(gl.COLOR_BUFFER_BIT)
    }else{
      this.ctx.setTransform(dpi,0,0,dpi,0,0)
      this.ctx.clearRect(0,0,w,h)
    }
  }
  point(p,size,c,alpha){
    const a=this.buf
    let n=this.n
    a[n++]=p[0];a[n++]=p[1];a[n++]=size;a[n++]=c[0];a[n++]=c[1];a[n++]=c[2];a[n++]=alpha
    this.n=n
  }
  show(){
    const g=this.gl
    if(g){
      g.bufferData(g.ARRAY_BUFFER,this.buf.subarray(0,this.n),g.STREAM_DRAW)
      g.drawArrays(g.POINTS,0,this.n/7)
    }else{
      const c=this.ctx,a=this.buf
      for(let i=0;i<this.n;i+=7){
        c.fillStyle='rgba('+Math.round(255*a[i+3])+','+Math.round(255*a[i+4])+','+Math.round(255*a[i+5])+','+a[i+6]+')'
        c.beginPath();c.arc(a[i],a[i+1],a[i+2]*.092,0,Math.PI*2);c.fill()
      }
    }
  }
}
class TorusView {
  constructor(wire,glow){
    this.wire=wire;this.c=wire.getContext('2d');this.light=new SeedLight(glow)
    this.yaw=.38;this.pitch=.52;this.zoom=1
    this.rgb=[[.24,1,.81],[1,.62,.25],[.69,.51,1]]
  }
  render(model,t,p,style){
    const {sin,cos,PI}=Math, M=TorusModel, S=TORUS_SHELL
    const w=this.wire.clientWidth,h=this.wire.clientHeight,ratio=Math.min(2,devicePixelRatio||1)
    for(const canvas of [this.wire,this.light.canvas]){
      if(canvas.width!==Math.round(w*ratio)||canvas.height!==Math.round(h*ratio)){
        canvas.width=Math.round(w*ratio);canvas.height=Math.round(h*ratio)
      }
    }
    if(!w||!h)return
    const c=this.c,L=this.light
    c.setTransform(ratio,0,0,ratio,0,0)
    c.clearRect(0,0,w,h)
    L.begin(w,h,ratio)
    const ca=cos(this.yaw),sa=sin(this.yaw),cb=cos(this.pitch),sb=sin(this.pitch)
    const scale=Math.min(w*.35,(h-87)/(2.55*(.43+.57*Math.abs(sb))))*this.zoom
    function xy([x,y,z]){
      const a=ca*x-sa*y,b=sa*x+ca*y,depth=cb*b-sb*z
      const k=scale/(1+.065*depth)
      return [w/2+k*a,h*.516-k*(sb*b+cb*z),depth]
    }
    const line=(points,color,width=1,close=false,fill='')=>{
      c.beginPath()
      for(const v of points){const [x,y]=xy(v);c.lineTo(x,y)}
      if(close)c.closePath()
      if(fill){c.fillStyle=fill;c.fill()}
      c.strokeStyle=color;c.lineWidth=width;c.stroke()
    }
    const circle=(n,f)=>Array.from({length:n+1},(_,i)=>f(i*2*PI/n))
    const ring=(a,b)=>[(M.R+M.r*cos(b))*cos(a),(M.R+M.r*cos(b))*sin(a),M.r*sin(b)]
    const origin=xy([0,0,0])
    if(style.grid){
      for(let i=0;i<20;i++)line(circle(120,a=>ring(a,i*PI/10)),i%5?'#467ea436':'#6ea4bd59',i%5?.65:1)
      for(let i=0;i<48;i++)line(circle(32,b=>ring(i*PI/24,b)),i%4?'#4a839731':'#68b7c94d',.75)
      for(let i=0;i<120;i++){
        const a=PI*i/60
        const u=(r)=>[r*cos(a),r*sin(a),0]
        line([u(1.306),u(i%10?1.32:1.351)],i%10?'#6082995f':'#94d3e799')
      }
    }
    const gate=p.gated?model.gateMask(t):3
    if(style.shell){
      for(const m of [1,.84]){
        for(const panel of S.panels)line(panel.map(id=>S.points[id].map(x=>x*m)),
          m===1?'#95c5de9f':'#ffb6778a',1.05,true,m===1?'#33556f12':'#ffb67705')
      }
      for(const pt of S.points)L.point(xy(pt),12,[.67,.86,1],.88)
    }
    if(model.routes.length)for(const s of [-1,1])for(let j=0;j<3;j++){
      const pts=Array.from({length:129},(_,i)=>M.path({j,side:s,spin:p.step},i/128))
      line(pts,'#84cadd21',1)
    }
    for(let k=0;k<6;k++){
      const sign=k<3?1:-1,j=k%3,q=M.gap(sign,j),v=xy(q)
      const opened=gate&(sign>0?2:1)
      const color=opened?'#b0dfefba':'#ff8f7e88'
      if(style.shell){
        line(S.gaps[k].map(n=>S.points[n]),color,1.2,true,opened?'#6ccfe51a':'#fc74681c')
        line([[0,0,0],q],'#97bdd052',.8)
      }
      L.point(v,18,opened?[.89,.99,1]:[1,.36,.27],1)
    }
    const counts={pending:0,flight:0,waiting:0,center:0,returned:0,laps:0}
    const size=model.routes.length<12?34:model.routes.length<140?24:17
    const trails=model.routes.length<160?28:model.routes.length<640?13:7
    const dots=[]
    for(const route of model.routes){
      const a=M.at(route,t)
      counts[a.status]++
      counts.laps+=a.lap
      if(a.status==='pending'||a.status==='returned')continue
      const col=this.rgb[route.channel],pt=xy(a.p)
      const radius=size*(1-.16*pt[2])
      if(style.tails && a.status==='flight'){
        const span=Math.min(a.u,.095, .20/Math.max(1,Math.abs(route.spin)))
        for(let k=trails;k>0;k--){
          const u=k/trails
          L.point(xy(M.path(a,a.u-span*u)),radius*(1-.58*u),col,.4*(1-u))
        }
      }
      dots.push([pt,radius,col])
    }
    dots.sort((a,b)=>b[0][2]-a[0][2])
    for(const [pt,r,col] of dots){
      L.point(pt,r,col,.97)
      if(size>=24)L.point(pt,r*.37,[1,1,1],.8)
    }
    L.point(origin,62,[.22,.85,1],.45)
    L.point(origin,29,[.9,1,1],1)
    L.show()
    return counts
  }
}
