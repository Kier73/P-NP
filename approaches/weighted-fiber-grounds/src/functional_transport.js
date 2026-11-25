// DGN-009: exact constant-fiber elimination and reusable reduced sources.
function makeReduction(B){
"use strict";
const bind=s=>JSON.stringify({kind:s.kind,n:s.n,clauses:s.clauses}),same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),sort=a=>[...new Set(a)].sort((a,b)=>a-b);
const valid=s=>s?.kind==="cnf"&&Number.isInteger(s.n)&&s.n>=1&&s.n<=512&&Array.isArray(s.clauses)&&s.clauses.length<=4096&&s.clauses.every(c=>Array.isArray(c)&&c.length<=12&&c.every(l=>Number.isInteger(l)&&l&&Math.abs(l)<=s.n));
const iface=(s,K)=>Array.isArray(K)&&K.every((v,i)=>Number.isInteger(v)&&v>=1&&v<=s.n&&(!i||K[i-1]<v));
function meter(limit){if(!Number.isSafeInteger(limit)||limit<0||limit>20000000)throw Error("budget-config");return {work:0,left(){return limit-this.work},tick(n=1){if(this.work+n>limit)throw Error("budget");this.work+=n}}}
function compact(s,active,live,K,T){
 const variables=[...live].sort((a,b)=>a-b),map=new Map(variables.map((v,i)=>[v,i+1])),clauses=[];
 for(const id of active){const c=s.clauses[id];T.tick(c.length+1);clauses.push(c.map(l=>Math.sign(l)*map.get(Math.abs(l))))}
 return {variables,source:variables.length?{kind:"cnf",n:variables.length,clauses}:{kind:"cnf",n:1,clauses:[...clauses,[1]]},interface:K.map(v=>map.get(v))};
}
function neighbor(s,v,ids,T){const a=[];for(const i of ids)for(const l of s.clauses[i]){T.tick();if(Math.abs(l)!==v)a.push(Math.abs(l))}return sort(a)}
function multiplicity(s,v,ids,ns,T){
 const idx=new Map(ns.map((x,i)=>[x,i]));let constant=null;
 for(let a=0;a<2**ns.length;a++){let count=0;for(let b=0;b<2;b++){T.tick();let good=true;for(const i of ids){const c=s.clauses[i];T.tick(c.length+1);if(!c.some(l=>(Math.abs(l)===v?b:((a>>idx.get(Math.abs(l)))&1))===Number(l>0))){good=false;break}}if(good)count++}
 if(constant===null)constant=count;if(constant!==count||!count)return 0}
 return constant;
}
function prepare(s,K,{work=5000000,support=4}={}){
 if(!valid(s)||!iface(s,K)||!Number.isInteger(support)||support<0||support>8)throw Error("input");
 const T=meter(work),keep=new Set(K),live=new Set(Array.from({length:s.n},(_,i)=>i+1)),active=new Set(s.clauses.map((_,i)=>i)),inc=Array.from({length:s.n+1},()=>new Set()),steps=[];let scale=1n,examined=0;
 try{
 for(let i=0;i<s.clauses.length;i++)for(const l of s.clauses[i]){T.tick();inc[Math.abs(l)].add(i)}
 const queue=[...live].filter(v=>!keep.has(v)),pending=new Set(queue);
 for(let at=0;at<queue.length;at++){
  const v=queue[at];pending.delete(v);if(!live.has(v))continue;T.tick();examined++;
  const ids=[...inc[v]].sort((a,b)=>a-b),ns=neighbor(s,v,ids,T);if(ns.length>support)continue;
  const c=multiplicity(s,v,ids,ns,T);if(!c)continue;
  steps.push({v,ids,neighbors:ns,multiplicity:c});scale*=BigInt(c);live.delete(v);
  for(const i of ids){active.delete(i);for(const l of s.clauses[i]){T.tick();inc[Math.abs(l)].delete(i)}}
  for(const u of ns){T.tick();if(live.has(u)&&!keep.has(u)&&!pending.has(u)){pending.add(u);queue.push(u)}}
 }
 const residual=compact(s,active,live,K,T);
 return {status:"exact",version:"DGN-009-reduction-v1",source:bind(s),interface:K.slice(),steps,scale:String(scale),residual,metrics:{work:T.work,examined,eliminated:steps.length}};
 }catch(e){if(e.message==="budget")return {status:"UNKNOWN",reason:"budget",metrics:{work:T.work,examined,eliminated:steps.length}};throw e}
}
function check(s,r,V){
 if(!valid(s)||r?.status!=="exact"||r.version!=="DGN-009-reduction-v1"||r.source!==bind(s)||!iface(s,r.interface)||!Array.isArray(r.steps)||r.steps.length>s.n)return false;
 const K=new Set(r.interface),live=new Set(Array.from({length:s.n},(_,i)=>i+1)),active=new Set(s.clauses.map((_,i)=>i)),occ=Array.from({length:s.n+1},()=>new Set());
 // Rebuild incidence from independently deduplicated clause scopes.
 for(let i=0;i<s.clauses.length;i++){V.tick(s.clauses[i].length+1);for(const v of new Set(s.clauses[i].map(Math.abs)))occ[v].add(i)}
 let scale=1n;
 for(const q of r.steps){
  V.tick();if(!Number.isInteger(q.v)||!live.has(q.v)||K.has(q.v)||![1,2].includes(q.multiplicity)||!Array.isArray(q.ids)||!Array.isArray(q.neighbors))return false;
  const ids=[...occ[q.v]].sort((a,b)=>a-b);if(!same(q.ids,ids)||ids.some(i=>!active.has(i)))return false;
  const ns=neighbor(s,q.v,ids,V);if(ns.length>8||!same(ns,q.neighbors)||ns.some(v=>!live.has(v)))return false;
  const a=Array(s.n+1);function visit(j){V.tick();if(j<ns.length){a[ns[j]]=0;if(!visit(j+1))return false;a[ns[j]]=1;return visit(j+1)}
   let count=0;for(const b of [0,1]){a[q.v]=b;let good=true;for(const i of ids){let sat=false;for(const l of s.clauses[i]){V.tick();if(a[Math.abs(l)]===Number(l>0))sat=true}if(!sat)good=false}if(good)count++}return count===q.multiplicity}
  if(!visit(0))return false;
  live.delete(q.v);scale*=BigInt(q.multiplicity);for(const i of ids){active.delete(i);for(const l of s.clauses[i]){V.tick();occ[Math.abs(l)].delete(i)}}
 }
 return String(scale)===r.scale&&same(compact(s,active,live,r.interface,V),r.residual);
}
function verifyReduction(s,r,{verification=10000000,telemetry=null}={}){let V;try{V=meter(verification);return check(s,r,V)}catch{return false}finally{if(telemetry&&V)telemetry.work=V.work}}
function bank(){
 const memory=B.bank();
 function run(s,K,{work=5000000,verification=10000000,support=4,width=16}={}){
  const T=meter(work),V=meter(verification),r=prepare(s,K,{work,support});T.tick(r.metrics.work);
  if(r.status!=="exact")return {status:"UNKNOWN",reason:"reduction",metrics:{producer:T.work,verification:0}};
  try{if(!check(s,r,V))throw Error("check");const g=memory.run(r.residual.source,r.residual.interface,{work:T.left(),verification:V.left(),width});T.tick(g.metrics.producer);V.tick(g.metrics.verification);
   if(g.status!=="exact")return {status:"UNKNOWN",reason:g.reason,metrics:{producer:T.work,verification:V.work,eliminated:r.steps.length,residualN:r.residual.variables.length}};
   return {status:"exact",version:"DGN-009-v1",source:bind(s),count:String(BigInt(r.scale)*BigInt(g.count)),reduction:r,ground:g,metrics:{producer:T.work,verification:V.work,eliminated:r.steps.length,residualN:r.residual.variables.length,prepared:g.metrics.prepared,reused:g.metrics.reused,shared:g.metrics.shared}};
  }catch(e){if(["budget","check"].includes(e.message))return {status:"UNKNOWN",reason:e.message,metrics:{producer:T.work,verification:V.work}};throw e}
 }
 return {run};
}
function verify(s,r,{verification=10000000,width=16}={}){
 try{const V=meter(verification);if(!valid(s)||r?.status!=="exact"||r.version!=="DGN-009-v1"||r.source!==bind(s)||!check(s,r.reduction,V))return false;
 const a=r.reduction;if(!same(a.residual.interface,r.ground?.interface)||!B.verify(a.residual.source,r.ground,{verification:V.left(),width}))return false;
 return r.count===String(BigInt(a.scale)*BigInt(r.ground.count));
 }catch{return false}
}
return {prepare,verifyReduction,bank,verify};
}
module.exports=makeReduction(require('./persistent_regions.js'));
