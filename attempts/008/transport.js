"use strict";
const {quotient,verifyQuotient,lift}=require("./quotient.js");
const {capacity,verify}=require("../007/capacity.js");
function proxy(s,{seed=8102,hide=true,scramble=true}={}){
 let n=s.n;const clauses=[];const rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n;};
 // Each coordinate has a distinct proxy and two shared private drivers. Source demand uses x; mutex uses y.
 const y=Array.from({length:s.n},()=>++n);
 if(hide)for(let i=1;i<=s.n;i++){const a=++n,b=++n;for(const v of [i,y[i-1]])for(let k=0;k<8;k++){if(((k&1)^((k>>1)&1)^((k>>2)&1))!==0)clauses.push([v,a,b].map((l,j)=>(k>>j)&1?-l:l));}}
 else for(let i=1;i<=s.n;i++)clauses.push([-i,y[i-1]],[i,-y[i-1]]);
 for(const c of s.clauses)clauses.push(c.length===2&&c.every(l=>l<0)?c.map(l=>-y[-l-1]):c.slice());
 if(scramble){const perm=Array.from({length:n},(_,i)=>i+1);for(let i=n-1;i>0;i--){const j=rnd(i+1);[perm[i],perm[j]]=[perm[j],perm[i]];}const signs=perm.map(()=>rnd(2)?1:-1);for(let i=0;i<clauses.length;i++)clauses[i]=clauses[i].map(l=>Math.sign(l)*signs[Math.abs(l)-1]*perm[Math.abs(l)-1]);for(let i=clauses.length-1;i>0;i--){const j=rnd(i+1);[clauses[i],clauses[j]]=[clauses[j],clauses[i]];}}
 return {n,clauses};
}
function run(s,cap=3000000){
 const q=quotient(s,cap);if(q.status==="UNKNOWN")return {status:"UNKNOWN",work:q.work,q};
 if(!verifyQuotient(s,q))throw Error("quotient replay");
 if(q.status==="UNSAT")return {status:"UNSAT",work:q.work,q};
 const r=capacity(q.source,{cap:cap-q.work});let work=q.work+r.metrics.work;
 if(r.status!=="UNKNOWN"&&!verify(q.source,r))throw Error("capacity replay");
 if(r.status==="UNSAT")return {status:"UNSAT",work,q,r};
 if(r.status==="SAT"){const x=lift(s,q,r.witness,cap-work);work+=x.work;if(x.witness)return {status:"SAT",witness:x.witness,work,q,r};}
 return {status:"UNKNOWN",work,q,r};
}
function verifyRun(s,r){
 if(r.status==="SAT")return Array.isArray(r.witness)&&r.witness.length===s.n&&r.witness.every(b=>b===0||b===1)&&s.clauses.every(c=>c.some(l=>r.witness[Math.abs(l)-1]===Number(l>0)));
 if(r.status!=="UNSAT"||!verifyQuotient(s,r.q))return false;
 return r.q.status==="UNSAT"||r.q.status==="QUOTIENT"&&r.r?.status==="UNSAT"&&verify(r.q.source,r.r);
}
module.exports={proxy,run,verifyRun};
