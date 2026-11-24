"use strict";
const O=require("./observers.js"),P=require("./polynomial_orbit.js"),Q=require("./quasipolynomial.js"),E=require("./exponential_orbit.js"),S=require("./scaled_orbit.js"),N=require("./quadratic_norm.js"),G=require("./general_norm.js"),C=require("./norm_cone.js");
const binding=s=>JSON.stringify({coeff:s.coeff,initial:s.initial});
const valid=s=>s&&Array.isArray(s.coeff)&&s.coeff.length>=1&&s.coeff.length<=12&&Array.isArray(s.initial)&&s.initial.length===s.coeff.length&&[...s.coeff,...s.initial].every(x=>typeof x==="string"&&/^(0|-?[1-9][0-9]{0,38})$/.test(x));
function verify(s,r,limit=5000000,cap=100000){
 if(!valid(s)||r?.source!==binding(s))return false;
 if(r.method==="initial-zero")return r.status==="proved-zero"&&Number.isInteger(r.time)&&r.time>=0&&r.time<s.initial.length&&s.initial[r.time]==="0";
 if(r.method==="modular-frontier")return r.status==="proved-no-zero"&&O.verify(s,r.certificate,limit,cap);
 if(r.method==="polynomial-factor")return r.status===r.certificate?.status&&["proved-zero","proved-no-zero"].includes(r.status)&&P.verify(s,r.certificate)&&(r.status!=="proved-zero"||r.time===r.certificate.time);
 if(r.method==="norm-cone"){let c=r.certificate;return !!c&&r.status===c.status&&C.verify(s,c,limit);}
 if(r.method==="general-norm"){let c=r.certificate;return !!c&&r.status===c.status&&(r.status!=="proved-zero"||r.time===c.time)&&G.verify(s,c,limit);}
 if(r.method==="quadratic-norm"){let c=r.certificate;return !!c&&r.status===c.status&&(r.status!=="proved-zero"||r.time===c.time)&&N.verify(s,c,limit);}
 if(["cyclotomic-isolation","integer-spectral","scaled-cyclotomic"].includes(r.method)){let c=r.certificate;if(!c||r.status!==c.status||!["proved-zero","proved-no-zero"].includes(r.status)||r.status==="proved-zero"&&r.time!==c.time)return false;return r.method==="cyclotomic-isolation"?Q.verify(s,c,limit):r.method==="integer-spectral"?E.verify(s,c,{work:limit}):S.verify(s,c,{work:limit});}
 return false;
}
function run(s,{moduli=[2,3,5,7,11,13],orbitLimit=50000,joinWork=1000000,frontier=100000,verification=5000000,factorLimit=10000,quasiWork=3000000,maxPeriod=4096,spectralWork=3000000,spectralBits=32768,rootLimit=64,maxScale=8,scaledPeriod=120,normWork=3000000,normPeriod=60,generalWork=3000000,generalDet=32,generalTrace=12,generalPeriod=120,padicDepth=16,coneWork=3000000}={}){
 if(!valid(s))throw Error("source");
 const source=binding(s),initial=s.initial.indexOf("0");
 if(initial>=0)return {source,status:"proved-zero",method:"initial-zero",time:initial,attempts:[]};
 const a=O.exclude(s,moduli,{orbitLimit,joinWork,frontier,verification});
 if(a.status==="proved-no-zero")return {source,status:a.status,method:"modular-frontier",certificate:a,attempts:[]};
 const b=P.solve(s,{factorLimit});
 if(b.status!=="UNKNOWN"){
  let r={source,status:b.status,method:"polynomial-factor",certificate:b,...(b.status==="proved-zero"?{time:b.time}:{}),attempts:[a]};
  if(verify(s,r,verification,frontier))return r;
 }
 let attempts=[a,b];for(let [method,produce] of [["cyclotomic-isolation",()=>Q.solve(s,{work:quasiWork,verification,maxPeriod})],["integer-spectral",()=>E.solve(s,{work:spectralWork,verification,bits:spectralBits,rootLimit})],["scaled-cyclotomic",()=>S.solve(s,{work:spectralWork,verification,bits:spectralBits,maxScale,maxPeriod:scaledPeriod})]]){let c=produce();if(c.status!=="UNKNOWN"){let r={source,status:c.status,method,certificate:c,...(c.status==="proved-zero"?{time:c.time}:{}),attempts};if(verify(s,r,verification,frontier))return r;}attempts.push(c)}
 if(s.coeff.length>=2){let c=N.solve(s,{work:normWork,verification,maxPeriod:normPeriod});if(c.status!=="UNKNOWN"){let r={source,status:c.status,method:"quadratic-norm",certificate:c,...(c.status==="proved-zero"?{time:c.time}:{}),attempts};if(verify(s,r,verification,frontier))return r;}attempts.push(c)}
 if(s.coeff.length>=3){let c=G.solve(s,{work:generalWork,verification,maxDet:generalDet,maxTrace:generalTrace,maxPeriod:generalPeriod,padicDepth});if(c.status!=="UNKNOWN"){let r={source,status:c.status,method:"general-norm",certificate:c,...(c.status==="proved-zero"?{time:c.time}:{}),attempts};if(verify(s,r,verification,frontier))return r;}attempts.push(c)}
 if(s.coeff.length===4){let c=C.solve(s,{work:coneWork,verification,maxDet:generalDet,maxTrace:generalTrace});if(c.status!=="UNKNOWN"){let r={source,status:c.status,method:"norm-cone",certificate:c,attempts};if(verify(s,r,verification,frontier))return r;}attempts.push(c)}
 return {source,status:"UNKNOWN",attempts};
}
module.exports={run,verify};
