// DGN-007: qualified prepared boundary tables and source-keyed regional bank.
function makePersistent(A,R,transport){
"use strict";
const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),bind=s=>JSON.stringify({kind:s.kind,n:s.n,clauses:s.clauses}),sort=a=>[...new Set(a)].sort((a,b)=>a-b);
const valid=s=>s?.kind==="cnf"&&Number.isInteger(s.n)&&s.n>=1&&s.n<=512&&Array.isArray(s.clauses)&&s.clauses.length<=4096&&s.clauses.every(c=>Array.isArray(c)&&c.length<=12&&c.every(l=>Number.isInteger(l)&&l&&Math.abs(l)<=s.n));
const iface=(s,K)=>Array.isArray(K)&&K.every((v,i)=>Number.isInteger(v)&&v>=1&&v<=s.n&&(!i||K[i-1]<v));
const version=transport?"DGN-008-v1":"DGN-007-v1";
const integer=x=>typeof x==="string"&&/^(0|[1-9][0-9]*)$/.test(x);
function meter(limit){if(!Number.isSafeInteger(limit)||limit<0||limit>20000000)throw Error("budget");return {work:0,left(){return limit-this.work},tick(n=1){if(this.work+n>limit)throw Error("budget");this.work+=n}}}
function partition(s,K,T){
 const keep=new Set(K),parent=Array.from({length:s.n+1},(_,i)=>i);
 function root(v){while(parent[v]!==v){T.tick();parent[v]=parent[parent[v]];v=parent[v]}return v}
 const scopes=s.clauses.map(c=>{T.tick(c.length+1);return sort(c.map(Math.abs).filter(v=>!keep.has(v)))});
 for(const q of scopes)for(const v of q.slice(1)){T.tick();parent[root(v)]=root(q[0])}
 const rest=[],groups=new Map();for(let v=1;v<=s.n;v++){T.tick();if(keep.has(v))continue;let k=root(v);if(!groups.has(k))groups.set(k,{hidden:[],ids:[]});groups.get(k).hidden.push(v)}
 scopes.forEach((q,i)=>{T.tick();if(q.length)groups.get(root(q[0])).ids.push(i);else rest.push(i)});
 return {rest,groups:[...groups.values()].sort((a,b)=>a.hidden[0]-b.hidden[0])};
}
function local(s,g,T){
 const H=new Set(g.hidden),B=[];for(const i of g.ids)for(const l of s.clauses[i]){T.tick();if(!H.has(Math.abs(l)))B.push(Math.abs(l))}
 const boundary=sort(B),vars=[...boundary,...g.hidden],index=new Map(vars.map((v,i)=>[v,i+1]));
 const clauses=g.ids.map(i=>s.clauses[i].map(l=>Math.sign(l)*index.get(Math.abs(l))).sort((a,b)=>a-b)).sort((a,b)=>JSON.stringify(a).localeCompare(JSON.stringify(b)));
 return {boundary,source:{kind:"cnf",n:vars.length,clauses},k:boundary.length};
}
function translate(s,affine,T,independent=false){
 const groups=new Map();for(const c of s.clauses){T.tick(c.length+1);let v=sort(c.map(l=>Math.abs(l)-1)),key=v.join(",");if(!groups.has(key))groups.set(key,{scope:v,clauses:[]});groups.get(key).clauses.push(c)}
 const equations=[],factors=[];
 for(const {scope,clauses} of groups.values()){
  let cells=Array(2**scope.length).fill("1"),pos=new Map(scope.map((v,i)=>[v+1,i]));
  if(!independent){for(let x=0;x<cells.length;x++)for(const c of clauses){T.tick(c.length+1);if(!c.some(l=>((x>>pos.get(Math.abs(l)))&1)===Number(l>0)))cells[x]=null}}
  else{for(const c of clauses){let mask=0,pattern=0,taut=false;for(const l of c){T.tick();let b=1<<pos.get(Math.abs(l));if(mask&b&&Boolean(pattern&b)!==(l<0)){taut=true;break}mask|=b;if(l<0)pattern|=b}if(taut)continue;for(let x=0;x<cells.length;x++){T.tick();if((x&mask)===pattern)cells[x]=null}}}
  let rhs; if(affine&&scope.length){for(let b=0;b<2;b++){let match=true;for(let x=0;x<cells.length;x++){T.tick();let p=0;for(let i=0;i<scope.length;i++)p^=(x>>i)&1;if((cells[x]!==null)!==(p===b)){match=false;break}}if(match){rhs=b;break}}}
  if(rhs!==undefined)equations.push({vars:scope,rhs});else factors.push({scope,cells});
 }
 return {kind:"relations",domains:Array(s.n).fill(2),affine:equations,factors};
}
function key(l,width){return JSON.stringify([width,l.k,l.source])}
function verifyTemplate(l,t,V,width){
 if(!t||!["affine","literal"].includes(t.mode)||!Array.isArray(t.weights)||t.weights.length!==2**l.k||!t.weights.every(integer))return false;
 const q=translate(l.source,t.mode==="affine",V,true),boundary=Array.from({length:l.k},(_,i)=>i),audit={work:0};
 if(!same(t.plan?.boundary,boundary)||t.plan.cells>2**width||t.observation?.goal!=="count"||!same(t.weights,t.observation.values))return false;
 const ok=A.verifyObservation(q,t.plan,t.observation,V.left(),audit);V.tick(audit.work);return ok;
}
function prepareTemplate(l,T,V,width){
 for(const mode of ["affine","literal"]){
  const q=translate(l.source,mode==="affine",T),boundary=Array.from({length:l.k},(_,i)=>i),p=A.prepare(q,boundary,{work:T.left(),cells:2**width});T.tick(p.work);
  if(p.status!=="prepared"){if(mode==="affine"&&p.reason==="dependent-boundary")continue;throw Error("local-"+p.reason)}
  let handle;try{handle=A.open(q,p.plan,{verification:V.left()})}catch{V.tick(V.left());throw Error("local-verification")}
  V.tick(handle.admissionWork);const o=handle.query(q,"count",{work:T.left()});T.tick(o.work);
  if(o.status!=="exact")throw Error("local-"+o.reason);
  const t={mode,plan:p.plan,observation:o,weights:o.values};
  if(!verifyTemplate(l,t,V,width))throw Error("local-verification");
  return t;
 }
 throw Error("local-refused");
}
function gcd(a,b,T){while(b){T.tick();[a,b]=[b,a%b]}return a}
function residual(s,r,T){
 const idx=new Map(r.interface.map((v,i)=>[v,i])),factors=[];let scale=1n;
 for(const g of r.groups){const stored=r.templates[g.template].receipt.weights,weights=transport?transport.pull(stored,g.map,g.boundary.length,T):stored;let d=0n;for(const w of weights){T.tick();d=gcd(d,BigInt(w),T)}if(!d)d=1n;scale*=d;
  const cells=weights.map(w=>{T.tick();let x=BigInt(w)/d;if(!x)return null;let z=String(x);if(z.length>40)throw Error("weight-width");return z});factors.push({scope:g.boundary.map(v=>idx.get(v)),cells})}
 for(const id of r.rest){let c=s.clauses[id],scope=sort(c.map(l=>idx.get(Math.abs(l)))),p=new Map(scope.map((v,i)=>[v,i])),cells=[];for(let x=0;x<2**scope.length;x++){T.tick(c.length+1);cells.push(c.some(l=>((x>>p.get(idx.get(Math.abs(l))))&1)===Number(l>0))?"1":null)}factors.push({scope,cells})}
 if(!r.interface.length){T.tick(3);factors.push({scope:[0],cells:["1",null]})}
 if(factors.length>4096)throw Error("factor-count");
 return {scale:String(scale),source:{kind:"relations",domains:Array(Math.max(1,r.interface.length)).fill(2),affine:[],factors}};
}
function verify(s,r,{verification=10000000,width=16}={}){
 const V=meter(verification);try{
 if(!valid(s)||!Number.isInteger(width)||width<1||width>16||r?.version!==version||r.status!=="exact"||r.source!==bind(s)||!integer(r.count)||!iface(s,r.interface)||!Array.isArray(r.rest)||!Array.isArray(r.groups)||!Array.isArray(r.templates)||r.groups.length>s.n||r.templates.length>r.groups.length)return false;
 const K=new Set(r.interface),owned=new Set(),used=new Set(),checked=new Set(),keys=new Set();
 function claim(i){V.tick();if(!Number.isInteger(i)||i<0||i>=s.clauses.length||used.has(i))throw Error("coverage");used.add(i)}
 for(const i of r.rest){claim(i);V.tick(s.clauses[i].length);if(s.clauses[i].some(l=>!K.has(Math.abs(l))))return false}
 for(const g of r.groups){if(!iface(s,g.hidden)||!g.hidden.length||!Array.isArray(g.ids)||!iface(s,g.boundary)||g.boundary.length>10||g.boundary.some(v=>!K.has(v))||!Number.isInteger(g.template)||g.template<0||g.template>=r.templates.length)return false;
  const H=new Set(g.hidden);for(const v of H){V.tick();if(K.has(v)||owned.has(v))return false;owned.add(v)}
  for(const i of g.ids){claim(i);let c=s.clauses[i];V.tick(c.length);if(!c.some(l=>H.has(Math.abs(l)))||c.some(l=>!K.has(Math.abs(l))&&!H.has(Math.abs(l))))return false}
  const original=local(s,g,V),l=transport?transport.check(original,g.map,V):original,t=r.templates[g.template],k=key(l,width);
  if(!same(l.boundary,g.boundary)||t.key!==k)return false;
  if(!checked.has(g.template)){if(keys.has(k)||!verifyTemplate(l,t.receipt,V,width))return false;keys.add(k);checked.add(g.template)}
 }
 if(owned.size+K.size!==s.n||used.size!==s.clauses.length||checked.size!==r.templates.length)return false;
 const a=residual(s,r,V),audit={work:0};
 if(r.scale!==a.scale||!integer(r.residual?.value)||r.count!==String(BigInt(a.scale)*BigInt(r.residual.value)))return false;
 return R.verify(a.source,"partition",r.residual,V.left(),audit,2**width);
 }catch{return false}
}
function bank({maxTemplates=128}={}){
 if(!Number.isInteger(maxTemplates)||maxTemplates<0||maxTemplates>512)throw Error("bank");
 const cache=new Map();
 function run(s,K,{work=5000000,verification=10000000,width=16,boundaryCap=8}={}){
  if(!valid(s)||!iface(s,K)||!Number.isInteger(width)||width<1||width>16||!Number.isInteger(boundaryCap)||boundaryCap<0||boundaryCap>10)throw Error("input");
  const T=meter(work),V=meter(verification);let prepared=0,reused=0,shared=0;
  try{
   const p=partition(s,K,T),templates=[],groups=[],seen=new Map();
   for(const g of p.groups){
    const original=local(s,g,T);if(original.k>boundaryCap)throw Error("boundary");const l=transport?transport.choose(original,T):original,k=key(l,width);T.tick();
    let i=seen.get(k);if(i===undefined){let t=cache.get(k);if(t){reused++}else{t=prepareTemplate(l,T,V,width);prepared++;if(cache.size<maxTemplates)cache.set(k,t)}
     i=templates.length;templates.push({key:k,receipt:t});seen.set(k,i);
    }else shared++;
    groups.push({...g,boundary:l.boundary,template:i,...(transport?{map:l.map}: {})});
   }
   const r={version,status:"exact",source:bind(s),interface:K.slice(),rest:p.rest,groups,templates};
   const a=residual(s,r,T);r.scale=a.scale;r.residual=R.run(a.source,"partition",{work:T.left(),verification:V.left(),cells:2**width});
   T.tick(r.residual.attempts[0].work);V.tick(r.residual.attempts[0].verificationWork);if(r.residual.status!=="exact")throw Error("residual");
   r.count=String(BigInt(a.scale)*BigInt(r.residual.value));
   // Return a detached receipt, never the bank's private objects.
   return JSON.parse(JSON.stringify({...r,metrics:{producer:T.work,verification:V.work,prepared,reused,shared,bankSize:cache.size}}));
  }catch(e){if(e.message==="budget"||e.message.startsWith("local-")||["boundary","residual","weight-width","factor-count"].includes(e.message))return {status:"UNKNOWN",reason:e.message,metrics:{producer:T.work,verification:V.work,prepared,reused,shared,bankSize:cache.size}};throw e}
 }
 return {run,size:()=>cache.size};
}
return {bank,verify};
}
const A=require('../../adaptive-interpreter/src/prepared.js'),R=require('../../adaptive-interpreter/src/relations.js');
module.exports=makePersistent(A,R);
module.exports.withTransport=t=>makePersistent(A,R,t);
