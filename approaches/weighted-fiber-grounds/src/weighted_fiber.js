// DGN-002: exact weighted interface Ground; integer counts and source replay.
function makeWeightedGround(){
"use strict";
const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const bind=s=>JSON.stringify({kind:"cnf",n:s.n,clauses:s.clauses});
const sorted=a=>[...new Set(a)].sort((a,b)=>a-b);
const valid=s=>s?.kind==="cnf"&&Number.isInteger(s.n)&&s.n>=1&&s.n<=4096&&Array.isArray(s.clauses)&&s.clauses.length<=50000&&s.clauses.every(c=>Array.isArray(c)&&c.length<=12&&c.every(l=>Number.isInteger(l)&&l!==0&&Math.abs(l)<=s.n));
const iface=(s,k)=>Array.isArray(k)&&k.every((v,i)=>Number.isInteger(v)&&v>=1&&v<=s.n&&(!i||k[i-1]<v));
function meter(limit){if(!Number.isSafeInteger(limit)||limit<0||limit>20000000)throw Error("budget");return {work:0,tick(n=1){if(this.work+n>limit)throw Error("work");this.work+=n}}}
function partition(s,K,M){
 const keep=new Set(K),parent=Array.from({length:s.n+1},(_,i)=>i);
 function root(v){while(parent[v]!==v){M.tick();parent[v]=parent[parent[v]];v=parent[v]}return v}
 const scopes=s.clauses.map(c=>{M.tick(c.length+1);return sorted(c.map(Math.abs).filter(v=>!keep.has(v)))});
 for(const h of scopes)for(const v of h.slice(1)){M.tick();parent[root(v)]=root(h[0])}
 const groups=new Map(),rest=[];
 for(let v=1;v<=s.n;v++){M.tick();if(keep.has(v))continue;const r=root(v);if(!groups.has(r))groups.set(r,{hidden:[],ids:[]});groups.get(r).hidden.push(v)}
 scopes.forEach((h,i)=>{M.tick();if(h.length)groups.get(root(h[0])).ids.push(i);else rest.push(i)});
 return {rest,groups:[...groups.values()].sort((a,b)=>a.hidden[0]-b.hidden[0])};
}
function local(s,H,ids){const hidden=new Set(H);return sorted(ids.flatMap(i=>s.clauses[i].map(Math.abs).filter(v=>!hidden.has(v))))}
function evaluate(s,ids,a,M){for(const i of ids){const c=s.clauses[i];M.tick(c.length+1);if(!c.some(l=>a[Math.abs(l)]===Number(l>0)))return false}return true}
function bits(a,vs,x,M){for(let i=0;i<vs.length;i++){M.tick();a[vs[i]]=(x>>i)&1}}
function buildTable(s,g,M,width){
 const k=local(s,g.hidden,g.ids),h=g.hidden;if(k.length+h.length>width)throw Error("width");
 const a=Array(s.n+1),rows=[];
 for(let x=0;x<2**k.length;x++){bits(a,k,x,M);let count=0,first=null;
  for(let y=0;y<2**h.length;y++){M.tick();bits(a,h,y,M);if(evaluate(s,g.ids,a,M)){count++;if(first===null)first=y}}
  M.tick();rows.push({count:String(count),witness:first});
 }
 return {...g,interface:k,rows};
}
function verifyInternal(s,r,limit){
 const M=meter(limit);
 try{
 if(!valid(s)||r?.version!=="DGN-002-v1"||r.status!=="exact"||r.source!==bind(s)||!iface(s,r.interface)||!Array.isArray(r.rest)||!Array.isArray(r.groups)||r.groups.length>s.n)return null;
 const K=new Set(r.interface),covered=new Set(),used=new Set();
 function claim(i){M.tick();if(!Number.isInteger(i)||i<0||i>=s.clauses.length||used.has(i))throw Error("coverage");used.add(i)}
 for(const i of r.rest){claim(i);M.tick(s.clauses[i].length);if(s.clauses[i].some(l=>!K.has(Math.abs(l))))return null}
 for(const g of r.groups){
  if(!iface(s,g.hidden)||!g.hidden.length||!Array.isArray(g.ids)||!iface(s,g.interface))return null;
  const H=new Set(g.hidden);for(const v of H){M.tick();if(K.has(v)||covered.has(v))return null;covered.add(v)}
  for(const i of g.ids){claim(i);const c=s.clauses[i];M.tick(c.length);if(!c.some(l=>H.has(Math.abs(l)))||c.some(l=>!K.has(Math.abs(l))&&!H.has(Math.abs(l))))return null}
  if(!same(local(s,g.hidden,g.ids),g.interface)||g.interface.length+g.hidden.length>18||!Array.isArray(g.rows)||g.rows.length!==2**g.interface.length)return null;
  // Independent replay: hidden coordinates first, then interface coordinates, accumulating by index.
  const a=Array(s.n+1),counts=Array(g.rows.length).fill(0),first=Array(g.rows.length).fill(null);
  function walk(vs,i,index,visit){M.tick();if(i===vs.length){visit(index);return}a[vs[i]]=0;walk(vs,i+1,index,visit);a[vs[i]]=1;walk(vs,i+1,index+2**i,visit)}
  walk(g.hidden,0,0,y=>walk(g.interface,0,0,x=>{if(evaluate(s,g.ids,a,M)){counts[x]++;if(first[x]===null||y<first[x])first[x]=y}}));
  for(let i=0;i<g.rows.length;i++){M.tick();if(g.rows[i]?.count!==String(counts[i])||g.rows[i]?.witness!==first[i])return null}
 }
 if(used.size!==s.clauses.length||covered.size+K.size!==s.n)return null;
 return {work:M.work};
 }catch{return null}
}
function verify(s,r,limit=10000000){return !!verifyInternal(s,r,limit)}
function prepare(s,K,{work=5000000,verification=10000000,width=16}={}){
 if(!valid(s)||!iface(s,K)||!Number.isInteger(width)||width<1||width>18)throw Error("source or width");
 const M=meter(work);let r;
 try{const p=partition(s,K,M);const groups=p.groups.map(g=>buildTable(s,g,M,width));r={version:"DGN-002-v1",status:"exact",source:bind(s),interface:K.slice(),rest:p.rest,groups,metrics:{producerWork:M.work,rows:groups.reduce((n,g)=>n+g.rows.length,0),largestLocalWidth:Math.max(0,...groups.map(g=>g.hidden.length+g.interface.length))}};
 const audit=verifyInternal(s,r,verification);if(!audit)return {status:"UNKNOWN",reason:"verification",metrics:r.metrics};r.metrics.verificationWork=audit.work;return r;
 }catch(e){if(["work","width"].includes(e.message))return {status:"UNKNOWN",reason:e.message,metrics:{producerWork:M.work}};throw e}
}
function admit(s,r,limit=10000000){
 const S=JSON.parse(JSON.stringify(s)),R=JSON.parse(JSON.stringify(r));const check=verifyInternal(S,R,limit);if(!check)return {status:"UNKNOWN",reason:"certificate"};
 function fiber(values,M,wantWitness){
  const a=Array(S.n+1);for(let i=0;i<values.length;i++){M.tick();a[R.interface[i]]=values[i]}
  if(!evaluate(S,R.rest,a,M))return {count:"0",witness:null};
  let count=1n;
  for(const g of R.groups){let index=0;for(let i=0;i<g.interface.length;i++){M.tick();index+=a[g.interface[i]]*2**i}
   M.tick();const row=g.rows[index];count*=BigInt(row.count);if(count===0n)return {count:"0",witness:null};
   if(wantWitness)bits(a,g.hidden,row.witness,M);
  }
  if(wantWitness&&!evaluate(S,S.clauses.map((_,i)=>i),a,M))throw Error("internal witness");
  return {count:String(count),witness:wantWitness?a.slice(1):null};
 }
 function observe(values,{work=3000000}={}){
  if(!Array.isArray(values)||values.length!==R.interface.length||!values.every(v=>v===0||v===1))throw Error("intention");
  const M=meter(work);try{return {status:"exact",...fiber(values,M,true),work:M.work}}catch(e){if(e.message==="work")return {status:"UNKNOWN",work:M.work};throw e}
 }
 function total({work=3000000}={}){
  const M=meter(work);if(R.interface.length>20)return {status:"UNKNOWN",reason:"interface-width",work:0};
  let sum=0n;try{for(let x=0;x<2**R.interface.length;x++){M.tick(R.interface.length+1);const values=R.interface.map((_,i)=>(x>>i)&1);sum+=BigInt(fiber(values,M,false).count)}
  return {status:"exact",count:String(sum),work:M.work}}catch(e){if(e.message==="work")return {status:"UNKNOWN",reason:"work",work:M.work};throw e}
 }
 return {status:"admitted",verificationWork:check.work,observe,total};
}
return {prepare,verify,admit};
}
module.exports=makeWeightedGround();
