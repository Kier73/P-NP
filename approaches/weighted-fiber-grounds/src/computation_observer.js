// DGN-013: compile a checked count computation into a conditional observer.
function makeObserver(D){
"use strict";
const authority=new WeakMap();
const bind=s=>JSON.stringify({kind:s.kind,n:s.n,clauses:s.clauses}),copy=x=>JSON.parse(JSON.stringify(x)),same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const valid=s=>s?.kind==="cnf"&&Number.isInteger(s.n)&&s.n>=1&&s.n<=512&&Array.isArray(s.clauses)&&s.clauses.length<=4096&&s.clauses.every(c=>Array.isArray(c)&&c.length<=12&&c.every(l=>Number.isInteger(l)&&l!==0&&Math.abs(l)<=s.n));
function meter(limit){if(!Number.isSafeInteger(limit)||limit<0||limit>20000000)throw Error("budget-config");return {work:0,left(){return limit-this.work},tick(n=1){if(n>this.left())throw Error("budget");this.work+=n}}}
function normalize(C,T){const m=new Map();for(const c of C){T.tick(c.length+1);let a=[...new Set(c)].sort((x,y)=>x-y);if(!a.some(x=>a.includes(-x)))m.set(a.join(","),a)}return [...m.values()].sort((a,b)=>a.length-b.length||(a.join(",")<b.join(",")?-1:a.join(",")>b.join(",")?1:0))}
function restrict(C,l,T,independent){const out=[];for(const c of C){T.tick(c.length+1);if(independent){let sat=false,d=[];for(const x of c){if(x===l)sat=true;else if(x!==-l)d.push(x)}if(!sat)out.push(d)}else if(!c.includes(l))out.push(c.filter(x=>x!==-l))}return normalize(out,T)}
function components(C,T,independent){
 const P=[],seen=new Set(),inc=new Map();
 if(!independent)for(let i=0;i<C.length;i++)for(const l of C[i]){T.tick();let v=Math.abs(l);if(!inc.has(v))inc.set(v,[]);inc.get(v).push(i)}
 for(let i=0;i<C.length;i++){T.tick();if(seen.has(i))continue;const q=[i],V=new Set();seen.add(i);
  for(let at=0;at<q.length;at++){let id=q[at];for(const l of C[id]){T.tick();let v=Math.abs(l);if(V.has(v))continue;V.add(v);
   if(independent){for(let j=0;j<C.length;j++){T.tick(C[j].length+1);if(!seen.has(j)&&C[j].some(x=>Math.abs(x)===v)){seen.add(j);q.push(j)}}}
   else for(const j of inc.get(v)){T.tick();if(!seen.has(j)){seen.add(j);q.push(j)}}
  }}
  P.push({V:[...V].sort((a,b)=>a-b),C:q.sort((a,b)=>a-b).map(j=>C[j])});
 }return P;
}
// Only called after native exact proof admission. Zero subgraphs may be
// pruned: every further conditioning of an empty solution set is empty.
function compile(s,r,T,independent=false){
 const nodes=Array(r.nodes.length).fill(null),parents=Array.from({length:r.nodes.length},()=>[]),watch=Array.from({length:s.n+1},()=>[]);
 function visit(i,V,C){
  T.tick(V.length+1);if(nodes[i])return;
  const q=r.nodes[i];let d={op:q.op,children:[],vars:[],count:q.count};
  nodes[i]=d;if(q.count==="0"){d.op="zero";return}
  if(q.op==="free")d.vars=V.slice();
  else if(q.op==="factor"){const active=new Set();for(const c of C)for(const l of c){T.tick();active.add(Math.abs(l))}d.vars=V.filter(v=>!active.has(v));d.children=[q.a];visit(q.a,V.filter(v=>active.has(v)),C)}
  else if(q.op==="unit"){d.vars=[Math.abs(q.l)];d.l=q.l;d.children=[q.a];visit(q.a,V.filter(v=>v!==Math.abs(q.l)),restrict(C,q.l,T,independent))}
  else if(q.op==="branch"){d.vars=[q.v];d.children=[q.a,q.b];const W=V.filter(v=>v!==q.v);visit(q.a,W,restrict(C,-q.v,T,independent));visit(q.b,W,restrict(C,q.v,T,independent))}
  else if(q.op==="product"){const p=components(C,T,independent);d.children=q.children.slice();for(let j=0;j<p.length;j++)visit(q.children[j],p[j].V,p[j].C)}
  else throw Error("proof");
  for(const v of d.vars){T.tick();watch[v].push(i)}
  for(const j of d.children){T.tick();parents[j].push(i)}
 }
 visit(r.root,Array.from({length:s.n},(_,i)=>i+1),normalize([...s.clauses,...(r.ledger?.clauses||[])],T));
 return {nodes,parents,watch,root:r.root};
}
function checkEvents(s,E){return Array.isArray(E)&&E.length<=s.n&&E.every(e=>e&&Number.isInteger(e.v)&&e.v>=1&&e.v<=s.n&&[0,1,2,3].includes(e.mask))&&new Set(E.map(e=>e.v)).size===E.length}
function evaluate(d,mask,get,T){
 T.tick(1+d.vars.length+d.children.length);
 if(d.op==="zero")return 0n;
 if(d.op==="free"||d.op==="factor"){let z=d.op==="free"?1n:get(d.children[0]);for(const v of d.vars){let m=mask(v);if(!m)return 0n;if(m===3)z<<=1n}return z}
 if(d.op==="unit")return mask(d.vars[0])&(d.l>0?2:1)?get(d.children[0]):0n;
 if(d.op==="branch"){let m=mask(d.vars[0]);return (m&1?get(d.children[0]):0n)+(m&2?get(d.children[1]):0n)}
 if(d.op==="product")return d.children.reduce((a,j)=>a*get(j),1n);
 throw Error("proof");
}
function open(s,r,{verification=1200000,work=600000}={}){
 if(!valid(s))throw Error("source");s=copy(s);const T=meter(work),V=meter(verification),audit={work:0};
 if(!D.verify(s,r,V.left(),audit))return {status:"UNKNOWN",reason:"proof",work:0,verificationWork:audit.work};
 V.tick(audit.work);
 try{
 const g=compile(s,r,T),N=g.nodes,values=N.map(d=>d?BigInt(d.count):null),masks=Array(s.n+1).fill(3);
 let revision=0;
 const metrics={nodes:N.filter(Boolean).length,originalNodes:N.length,work:T.work,verificationWork:V.work};
 function query(E,{expectedRevision=revision,work=600000}={}){
  if(!checkEvents(s,E))throw Error("events");if(expectedRevision!==revision)return {status:"UNKNOWN",reason:"stale-revision",revision,work:0};
  const T=meter(work),overlay=new Map(),dirty=new Set(),Q=[],newValues=new Map();
  try{for(const e of E){T.tick();if(masks[e.v]===e.mask)continue;overlay.set(e.v,e.mask);for(const i of g.watch[e.v]){T.tick();if(!dirty.has(i)){dirty.add(i);Q.push(i)}}}
   for(let at=0;at<Q.length;at++)for(const p of g.parents[Q[at]]){T.tick();if(!dirty.has(p)){dirty.add(p);Q.push(p)}}
   const mask=v=>overlay.get(v)??masks[v],get=i=>newValues.get(i)??values[i];
   for(const i of [...dirty].sort((a,b)=>a-b))newValues.set(i,evaluate(N[i],mask,get,T));
   const count=String(get(g.root));
   for(const [v,m] of overlay)masks[v]=m;for(const [i,z] of newValues)values[i]=z;
   revision++;return {status:"exact",version:"DGN-013-event-v1",events:copy(E),baseRevision:revision-1,revision,count,work:T.work,dirty:dirty.size};
  }catch(e){if(e.message==="budget")return {status:"UNKNOWN",reason:"budget",revision,work:T.work};throw e}
 }
 

 // Absolute, non-mutating observations of the admitted original proof.
 function peek(E,{work=600000}={}){
  if(!checkEvents(s,E))throw Error("events");
  const T=meter(work),mask=new Map(),dirty=new Set(),Q=[],z=new Map();
  try{for(const e of E){T.tick();if(e.mask===3)continue;mask.set(e.v,e.mask);for(const i of g.watch[e.v]){T.tick();if(!dirty.has(i)){dirty.add(i);Q.push(i)}}}
   for(let at=0;at<Q.length;at++)for(const p of g.parents[Q[at]]){T.tick();if(!dirty.has(p)){dirty.add(p);Q.push(p)}}
   const get=i=>z.get(i)??BigInt(N[i].count);
   for(const i of [...dirty].sort((a,b)=>a-b))z.set(i,evaluate(N[i],v=>mask.get(v)??3,get,T));
   return {status:"exact",count:String(get(g.root)),work:T.work,dirty:dirty.size};
  }catch(e){if(e.message==="budget")return {status:"UNKNOWN",reason:"budget",work:T.work};throw e}
 }

 function unrank(k,{work=600000}={}){
  const T=meter(work);try{
   if(typeof k!=="string"||!/^(0|[1-9][0-9]*)$/.test(k)||k.length>156)throw Error("rank");
   let rank=BigInt(k);if(rank>=BigInt(N[g.root].count))throw Error("rank");
   const a=Array(s.n+1).fill(-1);
   function put(v,b){T.tick();if(a[v]!==-1)throw Error("rank");a[v]=b}
   function visit(i,k){T.tick();const d=N[i];if(k<0n||k>=BigInt(d.count))throw Error("rank");
    if(d.op==="free"||d.op==="factor"){for(const v of d.vars){put(v,Number(k&1n));k>>=1n}if(d.op==="factor")visit(d.children[0],k);else if(k)throw Error("rank")}
    else if(d.op==="unit"){put(d.vars[0],Number(d.l>0));visit(d.children[0],k)}
    else if(d.op==="branch"){let left=BigInt(N[d.children[0]].count),b=Number(k>=left);put(d.vars[0],b);visit(d.children[b],b?k-left:k)}
    else if(d.op==="product"){for(const j of d.children){let n=BigInt(N[j].count);T.tick();visit(j,k%n);k/=n}if(k)throw Error("rank")}
    else throw Error("rank");
   }
   visit(g.root,rank);
   for(let v=1;v<=s.n;v++){T.tick();if(a[v]===-1)throw Error("rank")}
   return {status:"exact",rank:String(rank),witness:a.slice(1),work:T.work};
  }catch(e){if(["rank","budget"].includes(e.message))return {status:"UNKNOWN",reason:e.message,work:T.work};throw e}
 }

 
 function quote({work=600000,modelCap=256}={}){
  const T=meter(work);try{
   const count=BigInt(N[g.root].count);
   if(!Number.isInteger(modelCap)||modelCap<0||modelCap>4096)throw Error("cap");
   if(count>BigInt(modelCap))return {status:"UNKNOWN",reason:"model-cap",work:0};
   const totals=Array(N.length).fill(0n);
   for(let i=0;i<N.length;i++){const d=N[i];if(!d)continue;T.tick(1+d.children.length);let k=BigInt(d.count),z=k*BigInt(1+d.vars.length+(d.op==="product"?d.children.length:0));
    if(d.op==="branch")z+=totals[d.children[0]]+totals[d.children[1]];
    else if(d.op==="unit")z+=totals[d.children[0]];
    else if(d.op==="factor")z+=totals[d.children[0]]*(1n<<BigInt(d.vars.length));
    else if(d.op==="product")for(const j of d.children)z+=totals[j]*(k/BigInt(N[j].count));
    totals[i]=z;
   }
   let clauseCost=0;for(const c of s.clauses){T.tick(c.length+1);clauseCost+=c.length+1}
   const producer=totals[g.root]+count*BigInt(3*s.n),verification=count*BigInt(s.n+1+clauseCost);
   return {status:"exact",count:String(count),producer:String(producer),verification:String(verification),work:T.work};
  }catch(e){if(["budget","cap"].includes(e.message))return {status:"UNKNOWN",reason:e.message,work:T.work};throw e}
 }

 const handle={status:"admitted",...metrics,query,peek,unrank,revision:()=>revision,count:()=>String(values[g.root])};
 authority.set(handle,Object.freeze({source:bind(s),count:N[g.root].count,unrank,quote}));
 return handle;
 }catch(e){if(e.message==="budget")return {status:"UNKNOWN",reason:"compile",work:T.work,verificationWork:V.work};throw e}
}
// External receiver independently admits the original count proof once,
// reconstructs contexts with a distinct component algorithm, and re-evaluates
// every query recursively from scratch, without trusting dirty-node metadata.
function verifyBatch(s,r,events,{verification=10000000,telemetry=null}={}){
 let T;try{T=meter(verification);if(!valid(s)||!Array.isArray(events)||events.length>4096)return false;
 const a={work:0};let ok=D.verify(s,r,T.left(),a);T.tick(a.work);if(!ok)return false;
 const g=compile(s,r,T,true),m=Array(s.n+1).fill(3);let rev=0;
 for(const e of events){T.tick();if(e?.status!=="exact"||e.version!=="DGN-013-event-v1"||e.baseRevision!==rev||e.revision!==rev+1||!checkEvents(s,e.events))return false;
  for(const q of e.events){T.tick();m[q.v]=q.mask}
  let memo=new Map();function rec(i){T.tick();if(memo.has(i))return memo.get(i);const d=g.nodes[i];let z;
   if(d.op==="zero")z=0n;
   else if(d.op==="free"||d.op==="factor"){z=d.op==="free"?1n:rec(d.children[0]);for(let v of d.vars){T.tick();z*=BigInt(Number(Boolean(m[v]&1))+Number(Boolean(m[v]&2)))}}
   else if(d.op==="unit")z=m[d.vars[0]]&(d.l>0?2:1)?rec(d.children[0]):0n;
   else if(d.op==="branch"){z=0n;for(let b=0;b<2;b++){T.tick();if(m[d.vars[0]]&(1<<b))z+=rec(d.children[b])}}
   else if(d.op==="product"){z=1n;for(const j of d.children){T.tick();z*=rec(j)}}else throw Error("proof");
   memo.set(i,z);return z;
  }
  if(String(rec(g.root))!==e.count)return false;rev++;
 }return true;
 }catch{return false}finally{if(telemetry&&T)telemetry.work=T.work}
}
function qualified(h,s){const a=authority.get(h);return a&&valid(s)&&a.source===bind(s)?a:null}
return {open,verifyBatch,qualified};
}
module.exports=makeObserver(require('../../adaptive-interpreter/src/dense_count.js'));
