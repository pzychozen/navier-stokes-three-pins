// Both experiments use the rigid frame of analysis/sweep.py.
const TiltStudy = (() => {
  const {sin,cos,PI,sqrt,asin,exp}=Math, q=.84, nu=.1
  function frame(t,beta=PI/2) {
    const a=2*PI*t,c=cos(a),s=sin(a),h=q**t
    const b=beta*sin(6*a),v=sqrt(.75)*cos(b),w=sqrt(.75)*sin(b)
    return [[1,0,0],[-.5,v,w],[-.5,-v,-w]].map(([x,y,z])=>[h*(c*x-s*y),h*(s*x+c*y),h*z])
  }
  function crossing(){
    let l=0,h=1/24
    for(let n=0;n<60;n++){
      const m=(l+h)/2
      if(frame(m)[1][2]<.5)l=m;else h=m
    }
    return h
  }
  function local(H,mode,method){
    const b=mode==='full'?PI/2:asin(2/3), w=mode==='full'?1/12:.5
    const sums=[0,0]
    for(let k=0;k<24;k++)for(const p of [1,2]){
      const [x,y,z]=frame(k/24,b)[p].map(v=>H*v), r2=x*x+y*y
      const read=j=>{
        const t=method==='snapshot'?0:H*H*(k/24+(method==='paired'?0:j))
        return 2*x*sin(q**j*x)*cos(2*q**j*z)*exp(-.5*t)/(q**j*r2)
      }
      const a=read(0),v=read(1)
      const D=method==='three'?(a-2*v+read(2))/(1-q*q)**2:(a-v)/(1-q*q)
      sums[k%2]+=8*D/(24*r2)
    }
    const [low,high]=sums
    return {low,high,equal:.05*(low+high),weighted:nu*((1-w)*low+w*high),w}
  }
  function kernel(a,z){
    let total=0
    for(let i=-3;i<=3;i++)total+=exp(-((z+2*PI*i)**2)/(4*a))
    return sqrt(PI/a)*total
  }
  function heat(level){
    const s=2**(-level), c=1/sqrt(kernel(2*s,0)-1), tau=crossing()
    const initial=c*(kernel(s,0)-1)
    const lower=(sqrt(s)/PI)**(1/3)*c*(sqrt(PI/s)*exp(-.25)-1)
    function fraction(t,fast) {
      return c*(kernel(s+(fast?s:nu)*t,0)-1)/initial
    }
    return {s,initial,lower,tau,regular:fraction(tau,false),fast:fraction(tau,true)}
  }
  return {frame,crossing,local,heat}
})()
if(typeof module!=='undefined')module.exports=TiltStudy
