"use strict";
const {interfaceGround,verifyGround}=require("./interface.js");
const {exactGround}=require("./advance.js");
const {guided,verifyGuided}=require("./guided.js");
const {pigeonholes}=require("../006/pigeonholes.js");
function controls(){
 let seed=10112726;const rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n;};
 const stats={sources:0,grounds:0,backboneNegative:0,relationChecks:0,positiveRelations:0,paths:0,tamper:0,fullAuditTamper:0,provedPositive:0,provedNegative:0,unknown:0};
 const ev=(s,w)=>s.clauses.every(c=>c.some(l=>w[Math.abs(l)-1]===Number(l>0)));
 for(let t=0;t<180;t++){
 const n=5+rnd(5),clauses=[];for(let j=0;j<4+rnd(8);j++){const w=j%3===0?3:2,S=new Set();while(S.size<w)S.add(1+rnd(n));clauses.push([...S].map(v=>rnd(2)?v:-v));}
 const s={n,clauses},g=interfaceGround(s);stats.sources++;if(!verifyGround(s,g)||!exactGround(s,g))throw Error("audit");
 const W=Array.from({length:2**n},(_,b)=>Array.from({length:n},(_,i)=>(b>>i)&1)),sat=W.filter(w=>ev(s,w));
 if(g.status==="UNSAT"){if(sat.length)throw Error("backbone");stats.backboneNegative++;}
 else {stats.grounds++;stats.paths+=g.receipts.length;const keys=new Set(sat.map(w=>g.variables.map(v=>w[v-1]).join("")));
 for(let j=0;j<2**g.variables.length;j++){const w=Array.from({length:g.variables.length},(_,i)=>(j>>i)&1),a=ev(g.source,w),b=keys.has(w.join(""));if(a!==b)throw Error("projection");stats.relationChecks++;stats.positiveRelations+=Number(a);}
 if(g.receipts.length){const bad=JSON.parse(JSON.stringify(g));bad.receipts[0].path[0].source=-1;if(verifyGround(s,bad))throw Error("path tamper");stats.tamper++;const missing=JSON.parse(JSON.stringify(g));missing.receipts.shift();missing.source.clauses.shift();if(!verifyGround(s,missing)||exactGround(s,missing))throw Error("missing path audit");stats.fullAuditTamper++;}}
 const r=guided(s);if(r.status==="UNKNOWN")stats.unknown++;else {if(!verifyGuided(s,r)||(r.status==="SAT")!==!!sat.length)throw Error("guide");stats[r.status==="SAT"?"provedPositive":"provedNegative"]++;}
 }
 return stats;
}
function stress(){
 let seed=10112826;const rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n;};const rows=[];
 for(let t=0;t<24;t++){const n=16,clauses=[];for(let j=0;j<70;j++){const V=new Set();while(V.size<3)V.add(1+rnd(n));clauses.push([...V].map(v=>rnd(2)?v:-v));}const s={n,clauses};let truth=false;for(let b=0;b<2**n;b++)if(clauses.every(c=>c.some(l=>((b>>>(Math.abs(l)-1))&1)===Number(l>0)))){truth=true;break;}const r=guided(s);if(r.status!=="UNKNOWN"&&(!verifyGuided(s,r)||(r.status==="SAT")!==truth))throw Error("stress");rows.push({t,n,m:70,truth,status:r.status,work:r.work,terminal:r.terminal??null,nodes:r.r?.nodes??null});}
 const planted=[];
 for(const n of [32,64,128,384]){const w=Array.from({length:n},()=>rnd(2)),clauses=[];for(let j=0;j<Math.floor(4.3*n);j++){const V=new Set();while(V.size<3)V.add(1+rnd(n));const c=[...V].map(v=>rnd(2)?v:-v);if(!c.some(l=>w[Math.abs(l)-1]===Number(l>0)))c[0]=-c[0];clauses.push(c);}const s={n,clauses},r=guided(s);if(r.status==="UNSAT"||r.status==="SAT"&&!verifyGuided(s,r))throw Error("planted");planted.push({n,m:clauses.length,status:r.status,work:r.work,nodes:r.r?.nodes??null});}
 const php=[];for(const h of [3,4,5,8]){const s=pigeonholes(h),r=guided(s);if(r.status==="SAT"||r.status==="UNSAT"&&!verifyGuided(s,r))throw Error("pigeon");php.push({h,n:s.n,m:s.clauses.length,status:r.status,work:r.work,nodes:r.r?.nodes??null});}
 return {rows,planted,php};
}
module.exports={controls,stress};
if(require.main===module)console.log(JSON.stringify({controls:controls(),stress:stress()},null,2));
