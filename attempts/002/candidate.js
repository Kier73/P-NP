"use strict";
const projection=require("../001/projection.js");
const native=[["factored","factored_intention.js"],["canonical","canonical_fiber.js"],["obstruction","algorithm_formation.js"],["potential","residual_potential.js"],["portfolio","intention_portfolio.js"]].map(([name,f])=>[name,name==="potential"?{run:(s,{work})=>{const r=require("./sections.js").solve(s,{cap:work,strict:false});return {...r,metrics:{work:r.work}};}}:require("../../approaches/adaptive-interpreter/src/"+f)]);
function candidate(s,projection,native){
 const L=1+s.n+s.clauses.reduce((a,c)=>a+c.length+1,0),attempts=[];
 const source={kind:"cnf",n:s.n,clauses:s.clauses};
 const check=w=>Array.isArray(w)&&w.length===s.n&&w.every(b=>b===0||b===1)&&s.clauses.every(c=>c.some(l=>w[Math.abs(l)-1]===Number(l>0)));
 const p=projection.projected(s);
 attempts.push({route:"projection",status:p.status,metrics:p.metrics});
 if(p.status==="SAT"&&check(p.witness))return {status:"SAT",witness:p.witness,attempts};
 if(p.status==="UNSAT"&&projection.replay(s,p))return {status:"UNSAT",witness:null,attempts};
 for(const [name,backend] of native){
  const cap=Math.min((name==="factored"||name==="canonical"?backend.contract(source):native.find(([key])=>key==="portfolio")[1].cap(source)),16*L*L,3000000);
  try{
   const r=backend.run(source,{work:cap});
   attempts.push({route:name,status:r.status,reason:r.reason??null,metrics:r.metrics??null});
   if(r.status==="SAT"&&check(r.witness))return {status:"SAT",witness:r.witness,attempts};
   // Producer budget and separate replay budget are both charged in the formal machine contract.
   if(r.status==="UNSAT"&&backend.verify(source,r,cap))return {status:"UNSAT",witness:null,attempts};
  }catch(e){attempts.push({route:name,status:"UNKNOWN",reason:String(e.message??e)});}
 }
 return {status:"UNKNOWN",witness:null,attempts};
}
module.exports={run:s=>candidate(s,projection,native)};
if(require.main===module){const s=require("../001/planted-stress-evidence.json").outcomes.at(-1).source;console.log(JSON.stringify(module.exports.run(s),null,2));}
