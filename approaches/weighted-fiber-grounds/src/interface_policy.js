// DGN-004: paid source-only fast-path selection.
function makePolicy(N){
"use strict";
const valid=s=>s?.kind==="cnf"&&Number.isInteger(s.n)&&s.n>=1&&s.n<=512&&Array.isArray(s.clauses)&&s.clauses.length<=4096&&s.clauses.every(c=>Array.isArray(c)&&c.length<=12&&c.every(l=>Number.isInteger(l)&&l!==0&&Math.abs(l)<=s.n));
function plan(s,width,budget){
 if(!valid(s)||!Number.isInteger(width)||width<1||width>18||!Number.isSafeInteger(budget)||budget<0||budget>20000000)throw Error("input");
 let work=0;function tick(n=1){if(work+n>budget)throw Error("budget");work+=n}
 const all=Array.from({length:s.n},(_,i)=>i+1),adj=new Map(all.map(v=>[v,new Set()])),parent=all.map(v=>v);parent.unshift(0);
 function root(v){while(parent[v]!==v){tick();parent[v]=parent[parent[v]];v=parent[v]}return v}
 try{
  for(const c of s.clauses){tick(c.length+1);let q=[...new Set(c.map(Math.abs))];for(const v of q){for(const w of q){tick();if(v!==w)adj.get(v).add(w)}if(v!==q[0])parent[root(v)]=root(q[0])}}
  let sizes=new Map(),sum=0,max=0,hub=1;for(const v of all){tick();let k=root(v);sizes.set(k,(sizes.get(k)||0)+1);let d=adj.get(v).size;sum+=d;if(d>max){max=d;hub=v}}
  let largest=Math.max(...sizes.values()),routes=[];
  // A small connected component is a local Ground. A skewed degree is
  // only a candidate for a useful separator; the exact backend checks it.
  if(largest<=Math.min(width,6))routes.push([]);
  if(largest>width&&max>=4&&max*s.n>=3*sum)routes.push([hub]);
  routes.push(all);
  return {status:"planned",work,largest,degree:max,routes};
 }catch(e){if(e.message==="budget")return {status:"UNKNOWN",work,routes:[]};throw e}
}
function run(s,{work=5000000,verification=10000000,width=16,residualWidth=16}={}){
 if(!Number.isSafeInteger(work)||work<0||work>20000000||!Number.isSafeInteger(verification)||verification<0||verification>20000000)throw Error("budget");
 let p=plan(s,width,work),used=p.work,checked=0,attempts=[];
 for(const K of p.routes){let r=N.run(s,{fixed:K,work:work-used,verification:verification-checked,width,residualWidth});used+=r.metrics?.work??0;checked+=r.metrics?.verificationWork??0;attempts.push({interface:K.length,status:r.status,work:r.metrics?.work??0,verificationWork:r.metrics?.verificationWork??0});if(r.status==="exact")return {...r,policyMetrics:{work:used,verificationWork:checked,selectionWork:p.work,attempts}};
 if(used>=work||checked>=verification)break}
 return {status:"UNKNOWN",policyMetrics:{work:used,verificationWork:checked,selectionWork:p.work,attempts}};
}
return {plan,run,verify:N.verify};
}
module.exports=makePolicy(require('./interface_navigation.js'));
