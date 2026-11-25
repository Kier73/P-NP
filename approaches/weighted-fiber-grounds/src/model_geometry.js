// DGN-014: exact model geometry formed from an admitted computational proof.
function makeGeometry(D,O){
"use strict";
const bind=s=>JSON.stringify({kind:s.kind,n:s.n,clauses:s.clauses}),copy=x=>JSON.parse(JSON.stringify(x));
function meter(limit){if(!Number.isSafeInteger(limit)||limit<0||limit>20000000)throw Error("budget-config");return {work:0,left(){return limit-this.work},tick(n=1){if(n>this.left())throw Error("budget");this.work+=n}}}
const valid=s=>s?.kind==="cnf"&&Number.isInteger(s.n)&&s.n>=1&&s.n<=512&&Array.isArray(s.clauses)&&s.clauses.length<=4096&&s.clauses.every(c=>Array.isArray(c)&&c.length<=12&&c.every(l=>Number.isInteger(l)&&l!==0&&Math.abs(l)<=s.n));
function events(s,E){return Array.isArray(E)&&E.length<=s.n&&E.every(e=>e&&Number.isInteger(e.v)&&e.v>=1&&e.v<=s.n&&[0,1,2,3].includes(e.mask))&&new Set(E.map(e=>e.v)).size===E.length}
function checkModels(s,r,g,T){
 if(g?.version!=="DGN-014-model-set-v1"||g.source!==bind(s)||g.count!==r.count||!Array.isArray(g.models)||g.models.length>4096||String(g.models.length)!==g.count)return false;
 const seen=new Set();
 for(const a of g.models){T.tick(s.n+1);if(typeof a!=="string"||a.length!==s.n||!/^[01]+$/.test(a)||seen.has(a))return false;seen.add(a);
  for(const c of s.clauses){T.tick(c.length+1);if(!c.some(l=>a[Math.abs(l)-1]===(l>0?"1":"0")))return false}
 }return true;
}
function build(s,r,h,{work=600000,verification=1200000,modelCap=256}={}){
 if(!valid(s)||!Number.isInteger(modelCap)||modelCap<0||modelCap>4096)throw Error("input");
 const T=meter(work),V=meter(verification),a={work:0};
 if(!D.verify(s,r,V.left(),a))return {status:"UNKNOWN",reason:"proof",work:0,verificationWork:a.work};
 V.tick(a.work);
 try{
 if(BigInt(r.count)>BigInt(modelCap))return {status:"UNKNOWN",reason:"model-cap",work:0,verificationWork:V.work};
 const models=[];for(let i=0;i<Number(r.count);i++){let q=h.unrank(String(i),{work:T.left()});T.tick(q.work);if(q.status!=="exact")throw Error("rank");T.tick(s.n);models.push(q.witness.join(""))}
 const g={version:"DGN-014-model-set-v1",source:bind(s),count:r.count,models};
 if(!checkModels(s,r,g,V))throw Error("models");
 return {status:"exact",ground:g,work:T.work,verificationWork:V.work};
 }catch(e){if(["budget","rank","models"].includes(e.message))return {status:"UNKNOWN",reason:e.message,work:T.work,verificationWork:V.work};throw e}
}
function index(s,g,T,V){
 // One bit per verified original model; intersect per-coordinate signatures.
 const k=g.models.length,all=(1n<<BigInt(k))-1n,ones=Array(s.n+1).fill(0n);
 for(let i=0;i<k;i++)for(let v=1;v<=s.n;v++){T.tick();if(g.models[i][v-1]==="1")ones[v]|=1n<<BigInt(i)}
 let size=1;while(size<s.n)size*=2;const tree=Array(2*size).fill(all),m=Array(s.n+1).fill(3);let revision=0,count=String(k);
 function query(E,{expectedRevision=revision,work=600000}={}){
  if(!events(s,E))throw Error("events");if(expectedRevision!==revision)return {status:"UNKNOWN",reason:"stale-revision",revision,work:0};
  const T=meter(work),overlay=new Map(),changed=new Map(),dirty=new Set();const get=i=>overlay.get(i)??tree[i];
  try{
   for(const e of E){T.tick();if(m[e.v]===e.mask)continue;changed.set(e.v,e.mask);let p=size+e.v-1;T.tick();overlay.set(p,[0n,all^ones[e.v],ones[e.v],all][e.mask]);for(p>>=1;p;p>>=1){T.tick();dirty.add(p)}}
   for(const p of [...dirty].sort((a,b)=>b-a)){T.tick();overlay.set(p,get(2*p)&get(2*p+1))}
   let z=get(1),n=0;while(z){T.tick();z&=z-1n;n++}
   for(const [p,v] of overlay)tree[p]=v;for(const [v,mask] of changed)m[v]=mask;count=String(n);revision++;
   return {status:"exact",version:"DGN-014-event-v1",events:copy(E),baseRevision:revision-1,revision,count,work:T.work,dirty:dirty.size};
  }catch(e){if(e.message==="budget")return {status:"UNKNOWN",reason:"budget",revision,work:T.work};throw e}
 }
 return {status:"admitted",work:T.work,verificationWork:V.work,query,revision:()=>revision,count:()=>count};
}
function open(s,r,g,{work=600000,verification=1200000}={}){
 if(!valid(s))throw Error("source");let T=meter(work),V=meter(verification),a={work:0};
 try{
 let ok=D.verify(s,r,V.left(),a);V.tick(a.work);if(!ok||!checkModels(s,r,g,V))throw Error("proof");
 return index(s,g,T,V);
 }catch(e){if(["budget","proof"].includes(e.message))return {status:"UNKNOWN",reason:e.message,work:T.work,verificationWork:V.work};throw e}
}
function verifyBatch(s,r,g,Q,{verification=10000000,telemetry=null}={}){
 let T;try{T=meter(verification);if(!valid(s)||!Array.isArray(Q)||Q.length>4096)return false;
 const a={work:0},ok=D.verify(s,r,T.left(),a);T.tick(a.work);if(!ok||!checkModels(s,r,g,T))return false;
 const mask=Array(s.n+1).fill(3);let rev=0;
 for(const q of Q){T.tick();if(q?.status!=="exact"||q.version!=="DGN-014-event-v1"||q.baseRevision!==rev||q.revision!==rev+1||!events(s,q.events))return false;
 for(const e of q.events){T.tick();mask[e.v]=e.mask}
 let count=0;for(const a of g.models){let yes=true;for(let v=1;v<=s.n;v++){T.tick();if(!(mask[v]&(1<<Number(a[v-1])))){yes=false;break}}if(yes)count++}
 if(q.count!==String(count))return false;rev++;
 }return true;
 }catch{return false}finally{if(telemetry&&T)telemetry.work=T.work}
}

function quote(s,h,options){const a=O.qualified(h,s);return a?a.quote(options):{status:"UNKNOWN",reason:"authority",work:0}}
function promote(s,h,{work=600000,verification=1200000,modelCap=256}={}){
 if(!valid(s)||!Number.isInteger(modelCap)||modelCap<0||modelCap>4096)throw Error("input");
 const a=O.qualified(h,s),T=meter(work),V=meter(verification);
 if(!a)return {status:"UNKNOWN",reason:"authority",work:0,verificationWork:0};
 if(BigInt(a.count)>BigInt(modelCap))return {status:"UNKNOWN",reason:"model-cap",work:0,verificationWork:0};
 try{
  s=copy(s);const models=[];
  for(let i=0;i<Number(a.count);i++){let q=a.unrank(String(i),{work:T.left()});T.tick(q.work);if(q.status!=="exact")throw Error("rank");T.tick(s.n);models.push(q.witness.join(""))}
  const ground={version:"DGN-014-model-set-v1",source:bind(s),count:a.count,models};
  if(!checkModels(s,{count:a.count},ground,V))throw Error("models");
  return {...index(s,ground,T,V),ground:copy(ground)};
 }catch(e){if(["budget","rank","models"].includes(e.message))return {status:"UNKNOWN",reason:e.message,work:T.work,verificationWork:V.work};throw e}
}

return {build,open,verifyBatch,quote,promote};
}
module.exports=makeGeometry(require('../../adaptive-interpreter/src/dense_count.js'),require('./computation_observer.js'));
