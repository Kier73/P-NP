"use strict";
const {capacity,verify}=require("./capacity.js");
function allocation(allowed,holes,{hidden=false,scramble=false,seed=7102}={}){
 const rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n;};
 let n=0;const rows=allowed.map(a=>a.map(h=>({h,v:++n}))),clauses=[];
 for(const row of rows){const c=row.map(x=>x.v);if(c.length<=3)clauses.push(c);else{let prev=++n;clauses.push([c[0],c[1],prev]);for(let j=2;j<c.length-2;j++){let next=++n;clauses.push([-prev,c[j],next]);prev=next;}clauses.push([-prev,c.at(-2),c.at(-1)]);}}
 for(let h=0;h<holes;h++){
 const V=rows.flat().filter(x=>x.h===h).map(x=>x.v),z=hidden?++n:0;
 for(let i=0;i<V.length;i++)for(let j=i+1;j<V.length;j++){const c=[-V[i],-V[j]];if(hidden)clauses.push([...c,z],[...c,-z]);else clauses.push(c);}
 }
 if(scramble){const perm=Array.from({length:n},(_,i)=>i+1);for(let i=n-1;i>0;i--){let j=rnd(i+1);[perm[i],perm[j]]=[perm[j],perm[i]];}const sign=perm.map(()=>rnd(2)?1:-1);for(let i=0;i<clauses.length;i++)clauses[i]=clauses[i].map(l=>Math.sign(l)*sign[Math.abs(l)-1]*perm[Math.abs(l)-1]);for(let i=clauses.length-1;i>0;i--){let j=rnd(i+1);[clauses[i],clauses[j]]=[clauses[j],clauses[i]];}}
 return {n,clauses};
}
function oracle(allowed){
 let used=new Set();function run(i){if(i===allowed.length)return true;for(const h of allowed[i])if(!used.has(h)){used.add(h);if(run(i+1))return true;used.delete(h);}return false;}return run(0);
}
function campaign(){
 const fixed=[];
 const cases=[{name:"proper Hall subset",allowed:[[0,1],[0,1],[0,1],[2,3,4]],holes:5},{name:"hidden proper Hall subset",allowed:[[0,1],[0,1],[0,1],[2,3,4]],holes:5,hidden:true},{name:"hidden dense",allowed:Array.from({length:9},()=>Array.from({length:8},(_,i)=>i)),holes:8,hidden:true},{name:"satisfiable square",allowed:Array.from({length:5},()=>Array.from({length:5},(_,i)=>i)),holes:5}];
 for(const c of cases){const s=allocation(c.allowed,c.holes,{hidden:c.hidden,scramble:true}),r=capacity(s);if(r.status!=="UNKNOWN"&&(!verify(s,r)||(r.status==="SAT")!==oracle(c.allowed)))throw Error("fixed");
 fixed.push({name:c.name,n:s.n,m:s.clauses.length,status:r.status,metrics:r.metrics,demands:r.certificate?.demands.length,classes:r.certificate?.classes.length});}
 let seed=7112626;const rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n;};
 const stats={sources:0,sat:0,unsat:0,unknownSat:0,unknownUnsat:0,verified:0,tamper:0,hiddenProofs:0};const rows=[];
 for(let t=0;t<100;t++){const holes=2+rnd(6),d=2+rnd(8),allowed=Array.from({length:d},()=>{const r=[];for(let h=0;h<holes;h++)if(rnd(100)<65)r.push(h);if(!r.length)r.push(rnd(holes));return r;});const s=allocation(allowed,holes,{hidden:t%2===0,scramble:true,seed:7000+t}),truth=oracle(allowed),r=capacity(s);stats.sources++;if(r.status==="UNKNOWN")stats[truth?"unknownSat":"unknownUnsat"]++;else{if(!verify(s,r)||(r.status==="SAT")!==truth)throw Error("allocation");stats[r.status.toLowerCase()]++;stats.verified++;if(r.status==="UNSAT"){if(r.certificate.pairProofs.some(e=>e.proof.kind==="local"))stats.hiddenProofs++;const q={...r,certificate:{...r.certificate,demands:[...r.certificate.demands,r.certificate.demands[0]]}};if(verify(s,q))throw Error("tamper");stats.tamper++;}}
 rows.push({t,holes,d,truth,status:r.status,metrics:r.metrics});}
 return {fixed,stats,rows};
}
module.exports={allocation,oracle,campaign};
if(require.main===module)console.log(JSON.stringify(campaign(),null,2));
