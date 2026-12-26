// Compressed schedule records from analysis/clock_cases.csv. No estimator refit.
// Missing scales record means the policy never committed during this arc.
const ClockStudy = (() => {
  const records = {
    "3": {
      "s": 0.0006183142585247489,
      "z": 0.5047074497581894,
      "fast": {
        "scales": {
          "at": 0.0094375,
          "age": 0.0006040581766622721,
          "hat": 0.5026122166603616,
          "speed": 4.462618647808712
        },
        "outer_history": {
          "at": 0.0085625,
          "age": 0.0006415868724207486,
          "hat": 0.5084139259252883,
          "speed": 5.257838104812632
        },
        "guard": 9.933433023026236
      },
      "mixed": {
        "scales": {
          "at": 0.006500000000000001,
          "age": 0.0006281439962856476,
          "hat": 0.3861277126333016,
          "speed": 3.361565133543342
        },
        "outer_history": {
          "at": 0.006125,
          "age": 0.0006420929743486495,
          "hat": 0.38802018531431115,
          "speed": 3.6524334614375964
        },
        "guard": 12.176039564033953
      }
    },
    "367": {
      "s": 0.000002470374766049968,
      "z": 0.3552187919450062,
      "fast": {
        "outer_history": {
          "at": 0.0071875,
          "age": 0.0000024841926615965266,
          "hat": 0.3552385025412472,
          "speed": 641.569610650309
        },
        "guard": 4096
      },
      "mixed": {
        "outer_history": {
          "at": 0.0046875,
          "age": 0.0000024646664182931465,
          "hat": 0.2352167793515166,
          "speed": 277.2123126912971
        },
        "guard": 4096
      }
    },
    "485": {
      "s": 0.000004879151229495184,
      "z": 0.35168814270456383,
      "fast": {
        "outer_history": {
          "at": 0.0070625,
          "age": 0.0000048833150972826925,
          "hat": 0.3516942279619587,
          "speed": 232.08934229502012
        },
        "guard": 1700.3948874756695
      },
      "mixed": {
        "outer_history": {
          "at": 0.0045625,
          "age": 0.000004876006406440922,
          "hat": 0.2316862196299613,
          "speed": 124.18316111178561
        },
        "guard": 1874.2938957234373
      }
    }
  }
  const count=304,end=.019,cap=4096
  const rules={outer_history:'Outer history',guard:'Guard',scales:'Two scales',cap:'Fixed cap'}
  function tips(p){
    const outer=.84**p*Math.sqrt(.75)*Math.sin(Math.PI/2*Math.sin(12*Math.PI*p))
    return {outer,inner:.84*outer}
  }
  function excess(a,z){
    let sum=0
    for(let i=-1;i<=1;i++) sum+=Math.exp(-((z+2*Math.PI*i)**2)/(4*a))
    return Math.sqrt(Math.PI/a)*sum-1
  }
  function replay(id,suite,rule){
    const record=records[id], {s,z}=record, plan=record[suite]
    const choice=rule==='guard'?{...plan.outer_history,speed:plan.guard}:plan[rule]
    const {at,speed,hat,age}=choice||{at:rule==='cap'?0:end,speed:cap,hat:0,age:0}
    const time=p=>Math.min(p,at)/cap+Math.max(0,p-at)/speed
    const effort=(at*cap+(end-at)*speed)/end
    const initial=excess(s,0)
    // Dimensionless field after undoing gain and offset for display.
    function field(p,height,targetOnly=false){
      const a=s+.1*time(p), d=height-z
      return (excess(a,d)+(suite==='mixed'&&!targetOnly ? .4*excess(a,d+.12):0))/initial
    }
    const state=p=>({p,...tips(p),time:time(p),speed:p<at?cap:speed,
      estimate:p>=at&&age?{hat,age}:null})
    let lo=0,hi=end
    for(let n=0;n<52;n++){
      const m=(lo+hi)/2
      if(tips(m).inner<z)lo=m
      else hi=m
    }
    const cross=hi,arrival=time(cross),fraction=field(cross,z,true)
    const samples=Array.from({length:count+1},(_,j)=>{
      const p=j*(end/count)
      return field(p,tips(p).inner,true)
    })
    const sampled=Math.max(...samples),best=samples.indexOf(sampled)
    return {id,suite,rule,s,z,at,speed,hat,age,time,effort,field,state,cross,
      arrival,fraction,sampled,samples,best}
  }
  return {records,rules,count,end,cap,tips,replay}
})()
if(typeof module!=='undefined')module.exports=ClockStudy
