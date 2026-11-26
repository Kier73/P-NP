"use strict";
const {verifyQuotient}=require("./quotient.js");
const {verifyRun,run,proxy}=require("./transport.js");
const {capacity}=require("../007/capacity.js");
const {allocation,oracle}=require("../007/campaign.js");
function transportedEnergy(s,r){
 if(r.status!=="UNSAT"||!verifyRun(s,r))return null;
 const q=r.q;
 if(q.status==="UNSAT"){const S=new Set(q.contradiction.flatMap(i=>q.rows[i].source));return {deficit:1,congestion:1,lowerEnergy:1,obligations:1,sourceSupport:S.size};}
 const {nodes,demands,classes,pairProofs}=r.r.certificate;
 const relations=new Map(q.relations.map(x=>[x.v,x]));
 const clauseSupports=q.sourceIds.map(i=>{const S=new Set([i]);for(const l of s.clauses[i]){const e=relations.get(Math.abs(l));if(e)for(const j of e.rows)for(const k of q.rows[j].source)S.add(k);}return S;});
 const supports=[];
 for(const d of demands){const S=new Set(),seen=new Set(),todo=[d];while(todo.length){const i=todo.pop();if(seen.has(i))continue;seen.add(i);const e=nodes[i];if(Number.isInteger(e.source))for(const x of clauseSupports[e.source])S.add(x);else todo.push(...e.parents);}supports.push(S);}
 for(const e of pairProofs){const ids=e.proof.kind==="binary"?[e.proof.source]:e.proof.ids,S=new Set();for(const i of ids)for(const j of clauseSupports[i])S.add(j);supports.push(S);}
 const count=new Map();let K=0;for(const S of supports)for(const i of S){const v=(count.get(i)||0)+1;count.set(i,v);K=Math.max(K,v);}
 const deficit=demands.length-classes.length;if(!K||deficit<1)throw Error("invalid");
 return {deficit,congestion:K,lowerEnergy:Math.ceil(deficit/K),obligations:supports.length,sourceSupport:count.size};
}
function verifyEnergy(s,r,e){const a=transportedEnergy(s,r);return !!a&&Object.keys(a).every(k=>a[k]===e?.[k]);}
function campaign(){
 let seed=8112626;const rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n;};
 const stats={sources:0,negative:0,positive:0,baselineNegative:0,baselinePositive:0,translatedNegative:0,translatedPositive:0,unknown:0,tamper:0,energyChecked:0};
 const rows=[];
 for(let t=0;t<60;t++){
  const h=2+rnd(5),d=2+rnd(7),allowed=Array.from({length:d},()=>{const r=[];for(let j=0;j<h;j++)if(rnd(100)<65)r.push(j);if(!r.length)r.push(rnd(h));return r;});
  const raw=allocation(allowed,h),s=proxy(raw,{seed:8000+t}),truth=oracle(allowed),base=capacity(s),r=run(s);stats.sources++;stats[truth?"positive":"negative"]++;
  if(base.status!=="UNKNOWN"){if((base.status==="SAT")!==truth)throw Error("baseline");stats[truth?"baselinePositive":"baselineNegative"]++;}
  if(r.status==="UNKNOWN")stats.unknown++;else{if(!verifyRun(s,r)||(r.status==="SAT")!==truth)throw Error("translation");stats[truth?"translatedPositive":"translatedNegative"]++;if(!truth){const e=transportedEnergy(s,r);if(!verifyEnergy(s,r,e)||verifyEnergy(s,r,{...e,lowerEnergy:e.lowerEnergy+1}))throw Error("energy");stats.energyChecked++;const q=JSON.parse(JSON.stringify(r.q));if(q.status==="QUOTIENT"&&q.relations.length){q.relations[0].flip^=1;if(verifyQuotient(s,q))throw Error("tamper");stats.tamper++;}}}
  rows.push({t,h,d,n:s.n,m:s.clauses.length,truth,base:base.status,status:r.status,work:r.work,relations:r.q.relations?.length??0,energy:r.status==="UNSAT"?transportedEnergy(s,r):null});
 }
 return {seed:8112626,stats,rows};
}
module.exports={transportedEnergy,verifyEnergy,campaign};
if(require.main===module)console.log(JSON.stringify(campaign(),null,2));
