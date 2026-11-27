"use strict";
const {continueMotion,verifyContinuation}=require("./continuation.js");
const {motion}=require("../008/motion.js");
const {supportLedger,verifyLedger}=require("./ledger.js");
const {allocation}=require("../007/campaign.js");
function guardedProxy(s,seed=9102){
 let n=s.n;const clauses=[],y=Array.from({length:n},()=>++n);
 for(let i=1;i<=s.n;i++){const g=++n,h=++n,v=y[i-1];clauses.push([-g,-i,v],[-g,i,-v],[-h,-i,v],[-h,i,-v],[g,h]);}
 for(const c of s.clauses)clauses.push(c.length===2&&c.every(l=>l<0)?c.map(l=>-y[-l-1]):c.slice());
 const rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n;},perm=Array.from({length:n},(_,i)=>i+1);
 for(let i=n-1;i>0;i--){const j=rnd(i+1);[perm[i],perm[j]]=[perm[j],perm[i]];}const signs=perm.map(()=>rnd(2)?1:-1);
 for(let i=0;i<clauses.length;i++)clauses[i]=clauses[i].map(l=>Math.sign(l)*signs[Math.abs(l)-1]*perm[Math.abs(l)-1]);
 for(let i=clauses.length-1;i>0;i--){const j=rnd(i+1);[clauses[i],clauses[j]]=[clauses[j],clauses[i]];}
 return {n,clauses};
}
function boundary(){
 const rows=[];
 for(const [d,h] of [[3,2],[4,3],[4,4],[5,4],[5,5],[8,7]]){
  const s=guardedProxy(allocation(Array.from({length:d},()=>Array.from({length:h},(_,i)=>i)),h)),p=motion(s),r=continueMotion(s,p);
  if(r.status!=="UNKNOWN"&&(!verifyContinuation(s,r)||(r.status==="SAT")!==(d<=h)))throw Error("guard");
  rows.push({d,h,n:s.n,m:s.clauses.length,status:r.status,work:r.work,reason:r.reason??null,source:s});
 }
 let seed=9112826;const rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n;},stats={sources:0,negative:0,energyChecks:0,tamper:0,unknown:0};
 for(let t=0;t<120;t++){const n=1+rnd(9),clauses=[],m=2*n+rnd(4*n);for(let j=0;j<m;j++){let c=[],k=1+rnd(3);for(let h=0;h<k;h++)c.push((1+rnd(n))*(rnd(2)?1:-1));clauses.push(c);}const s={n,clauses};let best=m;for(let j=0;j<2**n;j++){const v=clauses.filter(c=>!c.some(l=>((j>>>(Math.abs(l)-1))&1)===Number(l>0))).length;if(v<best)best=v;}
 const p=motion(s),r=continueMotion(s,p);stats.sources++;if(best>0)stats.negative++;if(r.status==="UNKNOWN"){stats.unknown++;continue;}if(!verifyContinuation(s,r)||(r.status==="SAT")!==(best===0))throw Error("oracle");if(r.status==="UNSAT"){const e=supportLedger(s,r);if(!verifyLedger(s,r,e)||e.lowerEnergy>best||e.lowerEnergy<1)throw Error("energy");stats.energyChecks++;if(verifyLedger(s,r,{...e,lowerEnergy:e.lowerEnergy+1}))throw Error("tamper");stats.tamper++;}
 }
 return {rows,stats};
}
module.exports={guardedProxy,boundary};
if(require.main===module)console.log(JSON.stringify(boundary(),null,2));
