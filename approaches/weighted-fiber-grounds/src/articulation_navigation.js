// DGN-006: source-derived articulation interface and checked heterogeneous routes.
function makeSelector(C){
"use strict";
const valid=s=>s?.kind==="cnf"&&Number.isInteger(s.n)&&s.n>=1&&s.n<=512&&Array.isArray(s.clauses)&&s.clauses.length<=4096&&s.clauses.every(c=>Array.isArray(c)&&c.length<=12&&c.every(l=>Number.isInteger(l)&&l!==0&&Math.abs(l)<=s.n));
const meter=limit=>{if(!Number.isSafeInteger(limit)||limit<0||limit>20000000)throw Error("budget");return {work:0,tick(n=1){if(this.work+n>limit)throw Error("budget");this.work+=n}}};
function plan(s,{work=1000000}={}){
 if(!valid(s))throw Error("source");const T=meter(work),adj=Array.from({length:s.n+1},()=>new Set()),disc=Array(s.n+1).fill(0),low=disc.slice(),size=disc.slice(),parts=Array.from({length:s.n+1},()=>[]),components=[];let clock=0;
 try{
 for(const c of s.clauses){T.tick(c.length+1);const q=[...new Set(c.map(Math.abs))];for(const v of q)for(const w of q){T.tick();if(v!==w)adj[v].add(w)}}
 function dfs(v,p,vs){T.tick();disc[v]=low[v]=++clock;size[v]=1;vs.push(v);for(const w of adj[v]){T.tick();if(!disc[w]){dfs(w,v,vs);size[v]+=size[w];low[v]=Math.min(low[v],low[w]);if(low[w]>=disc[v])parts[v].push(size[w])}else if(w!==p)low[v]=Math.min(low[v],disc[w])}}
 for(let v=1;v<=s.n;v++){T.tick();if(!disc[v]){let vs=[];dfs(v,0,vs);components.push(vs)}}
 let candidates=[],max=Math.max(...components.map(c=>c.length)),base=components.reduce((z,c)=>z+c.length**2,0);
 for(const vs of components){let n=vs.length,other=Math.max(0,...components.filter(c=>c!==vs).map(c=>c.length));T.tick(components.length);
 for(const v of vs){let ps=parts[v].slice();T.tick(ps.length+1);let rest=n-1-ps.reduce((z,x)=>z+x,0);if(rest)ps.push(rest);if(ps.length<2)continue;
 candidates.push({K:[v],largest:Math.max(other,...ps),sumSquares:base-n*n+ps.reduce((z,x)=>z+x*x,0),pieces:ps.length});}}
 candidates.sort((a,b)=>a.largest-b.largest||a.sumSquares-b.sumSquares||a.K[0]-b.K[0]);const routes=[];
 // Avoid a speculative separator when all connected components are already small.
 if(max>18&&candidates.length&&candidates[0].largest<max)routes.push(candidates[0].K);
 routes.push([]);if(s.n>1)routes.push(Array.from({length:s.n},(_,i)=>i+1));
 return {status:"planned",work:T.work,largest:max,candidateCount:candidates.length,best:candidates[0]??null,routes};
 }catch(e){if(e.message==="budget")return {status:"UNKNOWN",work:T.work,routes:[]};throw e}
}
function run(s,{work=5000000,verification=10000000,width=16,boundaryCap=8,selection=1000000}={}){
 if(!Number.isSafeInteger(work)||work<0||work>20000000||!Number.isSafeInteger(verification)||verification<0||verification>20000000)throw Error("budget");
 const p=plan(s,{work:Math.min(work,selection)});let used=p.work,checked=0,attempts=[];
 for(const K of p.routes){const r=C.run(s,K,{work:work-used,verification:verification-checked,width,boundaryCap});const a=r.metrics.producerWork,b=r.metrics.verificationWork;used+=a;checked+=b;
 attempts.push({K,status:r.status,reason:r.reason??null,producer:a,verification:b});
 if(r.status==="exact")return {...r,selectionMetrics:{plan:p,attempts,producer:used,verification:checked}};
 if(used>=work||checked>=verification)break;}
 return {status:"UNKNOWN",selectionMetrics:{plan:p,attempts,producer:used,verification:checked}};
}
return {plan,run,verify:C.verify};
}
module.exports=makeSelector(require('./heterogeneous_ground.js'));
