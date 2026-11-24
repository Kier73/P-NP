"use strict";
const O=require("./observers.js"),P=require("./polynomial_orbit.js");
const binding=s=>JSON.stringify({coeff:s.coeff,initial:s.initial});
const valid=s=>s&&Array.isArray(s.coeff)&&s.coeff.length>=1&&s.coeff.length<=12&&Array.isArray(s.initial)&&s.initial.length===s.coeff.length&&[...s.coeff,...s.initial].every(x=>typeof x==="string"&&/^(0|-?[1-9][0-9]{0,38})$/.test(x));
function verify(s,r,limit=5000000,cap=100000){
 if(!valid(s)||r?.source!==binding(s))return false;
 if(r.method==="initial-zero")return r.status==="proved-zero"&&Number.isInteger(r.time)&&r.time>=0&&r.time<s.initial.length&&s.initial[r.time]==="0";
 if(r.method==="modular-frontier")return r.status==="proved-no-zero"&&O.verify(s,r.certificate,limit,cap);
 if(r.method==="polynomial-factor")return r.status===r.certificate?.status&&["proved-zero","proved-no-zero"].includes(r.status)&&P.verify(s,r.certificate)&&(r.status!=="proved-zero"||r.time===r.certificate.time);
 return false;
}
function run(s,{moduli=[2,3,5,7,11,13],orbitLimit=50000,joinWork=1000000,frontier=100000,verification=5000000,factorLimit=10000}={}){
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
 return {source,status:"UNKNOWN",attempts:[a,b]};
}
module.exports={run,verify};
