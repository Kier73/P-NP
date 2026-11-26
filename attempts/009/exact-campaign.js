"use strict";
const {continueMotion,verifyContinuation}=require("./continuation.js");
const {motion}=require("../008/motion.js");
const {reduce,replay,restore}=require("./reduce.js");
const {corpus}=require("../006/algebra.js");
function exactCampaign(){
 let seed=9112726;const rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n;};
 const stats={sources:0,projections:0,negative:0,relationChecks:0,sections:0,tamper:0};
 const evalF=(s,w)=>s.clauses.every(c=>c.some(l=>w[Math.abs(l)-1]===Number(l>0)));
 for(let t=0;t<180;t++){
  const n=rnd(9),clauses=[],m=rnd(19);for(let i=0;i<m;i++){const c=[],k=rnd(4);if(n)for(let j=0;j<k;j++)c.push((1+rnd(n))*(rnd(2)?1:-1));clauses.push(c);}const s={n,clauses};stats.sources++;
  for(const mode of ["mixed","all","pure","budget"]){
   const r=reduce(s,{mode});if(!replay(s,r))throw Error("replay");stats.projections++;
   const removed=new Set(r.trace.map(x=>x.v-1)),keys=new Set(),key=w=>w.filter((_,i)=>!removed.has(i)).join("");
   const W=Array.from({length:2**n},(_,b)=>Array.from({length:n},(_,i)=>(b>>i)&1));
   for(const w of W)if(evalF(s,w))keys.add(key(w));
   if(r.status==="UNSAT"){if(keys.size)throw Error("false negative");stats.negative++;}
   else for(const w of W){const a=evalF(r.source,w),b=keys.has(key(w));if(a!==b)throw Error("relation");stats.relationChecks++;if(a){const lift=restore(s,r,w);if(!lift||!evalF(s,lift)||key(lift)!==key(w))throw Error("section");stats.sections++;}}
   if(r.trace.length){const bad=JSON.parse(JSON.stringify(r));bad.trace[0].v=0;if(replay(s,bad))throw Error("tamper");stats.tamper++;}
  }
 }
 const dense={negative:0,positive:0,provedNegative:0,provedPositive:0,unknown:0};
 for(const x of corpus(5112826,30)){const p=motion(x.source),r=continueMotion(x.source,p);dense[x.count?"positive":"negative"]++;if(r.status==="UNKNOWN")dense.unknown++;else{if(!verifyContinuation(x.source,r)||(r.status==="SAT")!==!!x.count)throw Error("dense");dense[x.count?"provedPositive":"provedNegative"]++;}}
 return {stats,dense};
}
module.exports={exactCampaign};
if(require.main===module)console.log(JSON.stringify(exactCampaign(),null,2));
