// DGN-021: qualified signed-coordinate path transport of conditional observations.
function makeNetwork(X,O){
"use strict";
const copy=x=>JSON.parse(JSON.stringify(x)),same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),identity=n=>Array.from({length:n},(_,i)=>i+1);
const valid=s=>s?.kind==="cnf"&&Number.isInteger(s.n)&&s.n>=1&&s.n<=512&&Array.isArray(s.clauses)&&s.clauses.length<=4096&&s.clauses.every(c=>Array.isArray(c)&&c.length<=12&&c.every(l=>Number.isInteger(l)&&l&&Math.abs(l)<=s.n));
function meter(limit){if(!Number.isSafeInteger(limit)||limit<0||limit>20000000)throw Error("budget");return {work:0,left(){return limit-this.work},tick(n=1){if(n>this.left())throw Error("budget");this.work+=n}}}
function model(g){return g?.version==="DGN-021-network-v1"&&Array.isArray(g.sources)&&g.sources.length>=1&&g.sources.length<=32&&g.sources.every(valid)&&g.sources.every(s=>s.n===g.sources[0].n)&&Number.isInteger(g.root)&&g.root>=0&&g.root<g.sources.length&&Array.isArray(g.edges)&&g.edges.length<=128}
function index(g,T){
 if(!model(g))throw Error("network");
 const n=g.sources[0].n,ids=identity(n),norm=g.sources.map(s=>X.check({source:s,k:0},ids,T).source),adj=Array.from({length:g.sources.length},()=>[]);
 for(let i=0;i<g.edges.length;i++){const e=g.edges[i];T.tick();if(!e||!Number.isInteger(e.from)||!Number.isInteger(e.to)||e.from<0||e.to<0||e.from>=norm.length||e.to>=norm.length||e.from===e.to)throw Error("edge");
  const q=X.check({source:g.sources[e.from],k:0},e.map,T).source;
  if(!same(q,norm[e.to]))throw Error("edge");adj[e.from].push(i);
 }return adj;
}
function route(g,adj,from,T){
 let Q=[from],previous=new Map([[from,null]]);
 for(let i=0;i<Q.length;i++){const v=Q[i];T.tick();if(v===g.root)break;for(const j of adj[v]){T.tick();const e=g.edges[j];if(!previous.has(e.to)){previous.set(e.to,j);Q.push(e.to)}}}
 if(!previous.has(g.root))return null;
 const path=[];let v=g.root;while(v!==from){T.tick();let j=previous.get(v);path.push(j);v=g.edges[j].from}path.reverse();
 let map=identity(g.sources[0].n);for(const j of path){T.tick(map.length);map=X.compose(map,g.edges[j].map)}return {path,map};
}
function intention(g,from,E){return Number.isInteger(from)&&from>=0&&from<g.sources.length&&Array.isArray(E)&&E.length<=g.sources[0].n&&E.every(e=>e&&Number.isInteger(e.v)&&e.v>=1&&e.v<=g.sources[0].n&&[1,2].includes(e.mask))&&new Set(E.map(e=>e.v)).size===E.length}
function translate(E,map,T){const a=new Map();for(const e of E){T.tick();let l=map[e.v-1];a.set(Math.abs(l),l<0?3-e.mask:e.mask)}return a}
function delta(old,next,T){const E=[];for(const v of new Set([...old.keys(),...next.keys()])){T.tick();let a=old.get(v)??3,b=next.get(v)??3;if(a!==b)E.push({v,mask:b})}return E.sort((a,b)=>a.v-b.v)}
function open(g,proof,{work=600000,verification=4000000}={}){
 let V=meter(verification),T=meter(work);
 try{g=copy(g);const adj=index(g,V),edgeVerification=V.work,h=O.open(g.sources[g.root],proof,{work:T.left(),verification:V.left()});T.tick(h.work);V.tick(h.verificationWork);if(h.status!=="admitted")return {status:"UNKNOWN",reason:h.reason,work:T.work,verificationWork:V.work};
 let old=new Map(),rev=0,paths=new Map();
 function query(from,E,{work=600000,expectedRevision=rev}={}){
  if(!intention(g,from,E))throw Error("intention");if(expectedRevision!==rev)return {status:"UNKNOWN",reason:"stale",work:0,revision:rev};
  const M=meter(work);
  try{let r=paths.get(from);if(!r){r=route(g,adj,from,M);if(!r)return {status:"UNKNOWN",reason:"no-path",work:M.work,revision:rev};paths.set(from,r)}
   const next=translate(E,r.map,M),events=delta(old,next,M),q=h.query(events,{work:M.left()});M.tick(q.work);if(q.status!=="exact")return {status:"UNKNOWN",reason:q.reason,work:M.work,revision:rev};
   old=next;rev++;return {status:"exact",version:"DGN-021-query-v1",from,assumptions:copy(E),path:r.path.slice(),map:r.map.slice(),event:q,count:q.count,revision:rev,work:M.work};
  }catch(e){if(e.message==="budget")return {status:"UNKNOWN",reason:"budget",work:M.work,revision:rev};throw e}
 }
 return {status:"admitted",work:T.work,verificationWork:V.work,edgeVerification,query,revision:()=>rev};
 }catch(e){if(["budget","map","edge","network"].includes(e.message))return {status:"UNKNOWN",reason:e.message,work:T.work,verificationWork:V.work};throw e}
}
function verify(g,proof,Q,{verification=12000000,telemetry=null}={}){
 let T;try{T=meter(verification);if(!Array.isArray(Q)||Q.length>4096)return false;
 const adj=index(g,T),old=new Map(),events=[];let revision=0;
 for(const q of Q){T.tick();if(q?.status!=="exact"||q.version!=="DGN-021-query-v1"||q.revision!==++revision||!intention(g,q.from,q.assumptions)||!Array.isArray(q.path)||q.path.length>=g.sources.length)return false;
  // Walk each claimed edge; translate masks independently of composite-map application.
  let at=q.from,m=identity(g.sources[0].n),next=new Map(q.assumptions.map(e=>[e.v,e.mask])),seen=new Set([at]);
  for(const j of q.path){T.tick();if(!Number.isInteger(j)||!adj[at].includes(j))return false;const e=g.edges[j];at=e.to;if(seen.has(at))return false;seen.add(at);
   const a=new Map();for(const [v,b] of next){T.tick();const l=e.map[v-1];a.set(Math.abs(l),l<0?3-b:b)}next=a;
   m=m.map(v=>{T.tick();return Math.sign(v)*e.map[Math.abs(v)-1]});
  }
  if(at!==g.root||!same(m,q.map))return false;
  const E=[];for(const v of new Set([...old.keys(),...next.keys()])){T.tick();if((old.get(v)??3)!==(next.get(v)??3))E.push({v,mask:next.get(v)??3})}E.sort((a,b)=>a.v-b.v);
  if(!same(E,q.event?.events)||q.event?.count!==q.count)return false;events.push(q.event);old.clear();for(const [v,b] of next)old.set(v,b);
 }
 const a={work:0},ok=O.verifyBatch(g.sources[g.root],proof,events,{verification:T.left(),telemetry:a});T.tick(a.work);return ok;
 }catch{return false}finally{if(telemetry&&T)telemetry.work=T.work}
}
return {open,verify};
}
module.exports=makeNetwork(require('./coordinate_transport.js').transport,require('./computation_observer.js'));
