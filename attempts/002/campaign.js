"use strict";
const {solve,verify,verifyAudit}=require("./sections.js");
function campaign(retained){
 const settings=[{depth:1,strict:true},{depth:3,strict:true},{depth:3,strict:false}],seed0=820271,cap=3000000;
 let seed=seed0;const rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n;};
 const summarize=r=>{const {initial,log,...x}=r;return x;};
 const compare=(source,seed)=>settings.map(options=>{const r=solve(source,{...options,seed,cap});if(r.status==="SAT"&&!verify(source,r))throw Error("bad witness");return {options,...summarize(r)};});
 const target=compare(retained,2602);
 const aud=solve(retained,{depth:3,strict:false,audit:true,seed:2602,cap});const audit=verifyAudit(retained,aud);if(!audit.ok)throw Error("audit");
 const corrupted={...aud,log:aud.log.map(t=>({...t,vars:t.vars.slice()}))};corrupted.log.find(t=>t.kind==="section").after++;const tamperRejected=!verifyAudit(retained,corrupted).ok;if(!tamperRejected)throw Error("tamper");
 const holdout=[];
 for(const n of [128,256,384])for(let i=0;i<4;i++){
  const w=Array.from({length:n},()=>rnd(2)),clauses=[];
  for(let j=0;j<Math.floor(4.3*n);j++){const v=new Set();while(v.size<3)v.add(1+rnd(n));let c=[...v].map(x=>rnd(2)?x:-x);if(!c.some(l=>w[Math.abs(l)-1]===Number(l>0)))c[0]=-c[0];clauses.push(c);}
  const source={n,clauses};if(!verify(source,{status:"SAT",witness:w}))throw Error("generator");
  holdout.push({n,i,source,plantedWitness:w,results:compare(source,2602)});
 }
 let small={SAT:0,UNKNOWN:0,unsatOracle:0,audited:0};
 for(let j=0;j<100;j++){const n=1+rnd(7),clauses=Array.from({length:rnd(18)},()=>Array.from({length:rnd(4)},()=> (1+rnd(n))*(rnd(2)?1:-1)));const s={n,clauses};let sat=false;for(let b=0;b<2**n;b++)if(clauses.every(c=>c.some(l=>((b>>>(Math.abs(l)-1))&1)===Number(l>0)))){sat=true;break;}if(!sat)small.unsatOracle++;const r=solve(s,{cap:3000,strict:false,audit:true});small[r.status]++;if(r.status==="SAT"){if(!sat||!verifyAudit(s,r).ok)throw Error("small audit");small.audited++;}}
 return {seed0,cap,settings,target,auditedTarget:{...summarize(aud),audit,tamperRejected},holdout,small};
}
if(require.main===module){const prior=require("../001/planted-stress-evidence.json");console.log(JSON.stringify(campaign(prior.outcomes.at(-1).source),null,2));}
module.exports={campaign};
