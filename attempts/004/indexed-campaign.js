"use strict";
const {profileIndexed}=require("./profile.js");
const target=require("../002/fresh-counterexample.json").source;
function verify(s,r){return r.status==="SAT"&&Array.isArray(r.witness)&&r.witness.length===s.n&&r.witness.every(b=>b===0||b===1)&&s.clauses.every(c=>c.some(l=>r.witness[Math.abs(l)-1]===Number(l>0)));}
function campaign(){
 const configs=[[8,8],[8,16],[4,8],[4,16],[6,16],[8,24]];
 const retained=configs.map(([rounds,batch])=>{const r=profileIndexed(target,{rounds,batch});if(r.status==="SAT"&&!verify(target,r))throw Error("retained witness");return {rounds,batch,...r};});
 let seed=4112726;const rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n;};const holdout=[];
 for(const n of [128,256,384])for(let t=0;t<4;t++){const w=Array.from({length:n},()=>rnd(2)),clauses=[];for(let j=0;j<Math.floor(4.3*n);j++){let vs=new Set();while(vs.size<3)vs.add(1+rnd(n));let c=[...vs].map(v=>rnd(2)?v:-v);if(!c.some(l=>w[Math.abs(l)-1]===Number(l>0)))c[0]=-c[0];clauses.push(c);}const s={n,clauses};if(!verify(s,{status:"SAT",witness:w}))throw Error("planted source");const r=profileIndexed(s);if(r.status==="SAT"&&!verify(s,r))throw Error("holdout witness");holdout.push({n,t,status:r.status,metrics:r.metrics});}
 return {target:retained,holdoutSeed:4112726,holdout};
}
module.exports={campaign,verify};
if(require.main===module)console.log(JSON.stringify(campaign(),null,2));
