// DGN-022: exact weighted conditional observation transport across projections and signed maps.
function makeNetwork(F,X,O){
"use strict";
const copy=x=>JSON.parse(JSON.stringify(x)),same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),ids=n=>Array.from({length:n},(_,i)=>i+1);
const valid=s=>s?.kind==="cnf"&&Number.isInteger(s.n)&&s.n>=1&&s.n<=512&&Array.isArray(s.clauses)&&s.clauses.length<=4096&&s.clauses.every(c=>Array.isArray(c)&&c.length<=12&&c.every(l=>Number.isInteger(l)&&l&&Math.abs(l)<=s.n));
function meter(limit){if(!Number.isSafeInteger(limit)||limit<0||limit>20000000)throw Error("budget");return {work:0,left(){return limit-this.work},tick(n=1){if(!Number.isSafeInteger(n)||n<0||n>this.left())throw Error("budget");this.work+=n}}}
function graph(g,T){
 if(g?.version!=="DGN-022-network-v1"||!Array.isArray(g.sources)||!g.sources.length||g.sources.length>32||!g.sources.every(valid)||!Number.isInteger(g.root)||g.root<0||g.root>=g.sources.length||!Array.isArray(g.edges)||g.edges.length>128)throw Error("graph");
 const adj=g.sources.map(()=>[]),norm=new Map();
 for(let i=0;i<g.edges.length;i++){const e=g.edges[i];T.tick();if(!e||!Number.isInteger(e.from)||!Number.isInteger(e.to)||e.from===e.to||!g.sources[e.from]||!g.sources[e.to])throw Error("edge");
  const a=g.sources[e.from],b=g.sources[e.to];
  if(e.kind==="projection"){let v={work:0},ok=F.verifyReduction(a,e.proof,{verification:T.left(),telemetry:v});T.tick(v.work);if(!ok||!same(e.proof.residual.source,b))throw Error("projection")}
  else if(e.kind==="signed"){if(a.n!==b.n)throw Error("map");if(!norm.has(e.to))norm.set(e.to,X.check({source:b,k:0},ids(b.n),T).source);if(!same(X.check({source:a,k:0},e.map,T).source,norm.get(e.to)))throw Error("map")}
  else throw Error("edge");adj[e.from].push(i);
 }return adj;
}
function intention(g,from,E){return Number.isInteger(from)&&!!g.sources[from]&&Array.isArray(E)&&E.length<=g.sources[from].n&&E.every(e=>e&&Number.isInteger(e.v)&&e.v>=1&&e.v<=g.sources[from].n&&[1,2].includes(e.mask))&&new Set(E.map(e=>e.v)).size===E.length}
function route(g,adj,from,T){
 const Q=[from],prev=new Map([[from,null]]);for(let i=0;i<Q.length;i++){let v=Q[i];T.tick();if(v===g.root)break;for(const j of adj[v]){T.tick();let w=g.edges[j].to;if(!prev.has(w)){prev.set(w,j);Q.push(w)}}}
 if(!prev.has(g.root))return null;const path=[];for(let v=g.root;v!==from;){T.tick();const j=prev.get(v);path.push(j);v=g.edges[j].from}return path.reverse();
}
function canonical(M){return [...M.entries()].sort((a,b)=>a[0]-b[0])}
function merge(rows,cap,T){
 const m=new Map();for(const r of rows){T.tick(r.a.size+1);let k=JSON.stringify(canonical(r.a)),z=m.get(k);if(z)z.w+=r.w;else{if(m.size>=cap)throw Error("row-cap");m.set(k,r)}}return [...m.values()];
}
function project(s,e,rows,cap,T,independent){
 const p=e.proof;
 for(const q of p.steps){
  T.tick();let next=[];
  for(const r of rows){T.tick();let bit=r.a.get(q.v),a=new Map(r.a);T.tick(a.size);a.delete(q.v);
   if(bit===undefined||q.multiplicity===2){next.push({a,w:r.w*BigInt(bit===undefined?q.multiplicity:1)});continue}
   // For a fixed functional output, form its exact local preimage.
   // Each emitted row restricts every previously unassigned neighbor.
   const visit=(b)=>{
    T.tick(q.neighbors.length+1);let M=new Map(a);
    for(let j=0;j<q.neighbors.length;j++){let v=q.neighbors[j],z=b[j];if(M.has(v)&&M.get(v)!==z)return;M.set(v,z)}
    let sat=true;for(const i of q.ids){let c=s.clauses[i];T.tick(c.length+1);if(independent){let found=false;for(const l of c)if((Math.abs(l)===q.v?bit:M.get(Math.abs(l)))===Number(l>0))found=true;if(!found)sat=false}
     else if(!c.some(l=>(Math.abs(l)===q.v?bit:M.get(Math.abs(l)))===Number(l>0)))sat=false;if(!sat)break}
    if(sat){if(next.length>=cap)throw Error("row-cap");next.push({a:M,w:r.w})}
   };
   if(independent){let b=[];function rec(j){T.tick();if(j===q.neighbors.length){visit(b);return}for(let z of [0,1]){b[j]=z;rec(j+1)}}rec(0)}
   else for(let i=0;i<2**q.neighbors.length;i++)visit(q.neighbors.map((_,j)=>(i>>j)&1));
  }
  rows=merge(next,cap,T);
 }
 const m=new Map(p.residual.variables.map((v,i)=>[v,i+1]));T.tick(m.size);
 return merge(rows.map(r=>{let a=new Map();for(const [v,b] of r.a){T.tick();if(!m.has(v))throw Error("projection");a.set(m.get(v),b)}return {a,w:r.w}}),cap,T);
}
function translate(g,from,E,path,cap,T,independent=false){
 let rows=[{a:new Map(E.map(e=>[e.v,e.mask-1])),w:1n}],at=from,seen=new Set([at]);T.tick(E.length+1);
 for(const j of path){T.tick();const e=g.edges[j];if(!e||e.from!==at||seen.has(e.to))throw Error("path");seen.add(e.to);
  if(e.kind==="projection")rows=project(g.sources[at],e,rows,cap,T,independent);
  else rows=merge(rows.map(r=>{let a=new Map();for(const [v,b] of r.a){T.tick();let l=e.map[v-1];a.set(Math.abs(l),l<0?1-b:b)}return {a,w:r.w}}),cap,T);
  at=e.to;
 }
 if(at!==g.root)throw Error("path");
 return rows.map(r=>({assumptions:canonical(r.a).map(([v,b])=>({v,mask:b+1})),weight:String(r.w)})).sort((a,b)=>JSON.stringify(a.assumptions)<JSON.stringify(b.assumptions)?-1:JSON.stringify(a.assumptions)>JSON.stringify(b.assumptions)?1:0);
}
function open(g,proof,{work=600000,verification=4000000,rowCap=128}={}){
 let T=meter(work),V=meter(verification);if(!Number.isInteger(rowCap)||rowCap<1||rowCap>256)throw Error("row-cap");
 try{g=copy(g);const adj=graph(g,V),edgeVerification=V.work,h=O.open(g.sources[g.root],proof,{work:T.left(),verification:V.left()});T.tick(h.work);V.tick(h.verificationWork);if(h.status!=="admitted")return {status:"UNKNOWN",reason:h.reason,work:T.work,verificationWork:V.work};
 const paths=new Map();
 function query(from,E,{work=600000}={}){
  if(!intention(g,from,E))throw Error("intention");const M=meter(work);let phase="route";
  try{let path=paths.get(from);if(!path){path=route(g,adj,from,M);if(path===null)return {status:"UNKNOWN",reason:"no-path",work:M.work};paths.set(from,path)}
   phase="translation";const rows=translate(g,from,E,path,rowCap,M);let count=0n;phase="observation";
   for(const r of rows){M.tick();const q=h.peek(r.assumptions,{work:M.left()});M.tick(q.work);if(q.status!=="exact")throw Error("budget");r.count=q.count;count+=BigInt(r.weight)*BigInt(r.count)}
   return {status:"exact",version:"DGN-022-query-v1",from,assumptions:copy(E),path:path.slice(),rows,count:String(count),work:M.work};
  }catch(e){if(["budget","row-cap"].includes(e.message))return {status:"UNKNOWN",reason:e.message,phase,work:M.work};throw e}
 }
 return {status:"admitted",work:T.work,verificationWork:V.work,edgeVerification,query};
 }catch(e){if(["budget","graph","edge","projection","map"].includes(e.message))return {status:"UNKNOWN",reason:e.message,work:T.work,verificationWork:V.work};throw e}
}
function verify(g,proof,Q,{verification=12000000,telemetry=null,rowCap=128}={}){
 let T;try{T=meter(verification);if(!Number.isInteger(rowCap)||rowCap<1||rowCap>256||!Array.isArray(Q)||Q.length>4096)return false;graph(g,T);
 const events=[],old=new Map();
 for(const q of Q){T.tick();if(q?.status!=="exact"||q.version!=="DGN-022-query-v1"||!intention(g,q.from,q.assumptions)||!Array.isArray(q.path)||q.path.length>=g.sources.length||!Array.isArray(q.rows))return false;
  const expected=translate(g,q.from,q.assumptions,q.path,rowCap,T,true);if(!same(expected,q.rows.map(({assumptions,weight})=>({assumptions,weight}))))return false;let count=0n;
  for(const r of q.rows){T.tick();if(typeof r.count!=="string"||!/^(0|[1-9][0-9]*)$/.test(r.count)||r.count.length>156||events.length>=4096)return false;
   count+=BigInt(r.weight)*BigInt(r.count);const next=new Map(r.assumptions.map(e=>[e.v,e.mask])),changes=[];
   for(const v of new Set([...old.keys(),...next.keys()])){T.tick();if((old.get(v)??3)!==(next.get(v)??3))changes.push({v,mask:next.get(v)??3})}
   changes.sort((a,b)=>a.v-b.v);events.push({status:"exact",version:"DGN-013-event-v1",baseRevision:events.length,revision:events.length+1,events:changes,count:r.count});old.clear();for(const [v,b] of next)old.set(v,b);
  }if(q.count!==String(count))return false;
 }
 const a={work:0},ok=O.verifyBatch(g.sources[g.root],proof,events,{verification:T.left(),telemetry:a});T.tick(a.work);return ok;
 }catch{return false}finally{if(telemetry&&T)telemetry.work=T.work}
}
function qualifyGraph(g,{verification=4000000}={}){
 const T=meter(verification);
 try{return {status:"exact",adjacency:graph(g,T),work:T.work}}
 catch(e){if(["budget","graph","edge","projection","map"].includes(e.message))return {status:"UNKNOWN",reason:e.message,work:T.work};throw e}
}
return {open,verify,qualifyGraph};
}
module.exports=makeNetwork(require('./functional_transport.js'),require('./coordinate_transport.js').transport,require('./computation_observer.js'));
