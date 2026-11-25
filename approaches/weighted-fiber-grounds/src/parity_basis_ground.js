// DGN-025: exact local translation stabilizers and global invertible basis formation.
function makeBasis(R){
"use strict";
const bind=s=>JSON.stringify({kind:s.kind,n:s.n,clauses:s.clauses}),same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),uniq=a=>[...new Set(a)].sort((a,b)=>a-b),bit=i=>1n<<BigInt(i),bits=x=>{const a=[];while(x){const b=x&-x;a.push(b.toString(2).length-1);x^=b}return a};
const valid=s=>s?.kind==="cnf"&&Number.isInteger(s.n)&&s.n>=1&&s.n<=512&&Array.isArray(s.clauses)&&s.clauses.length<=4096&&s.clauses.every(c=>Array.isArray(c)&&c.length<=8&&c.every(l=>Number.isInteger(l)&&l!==0&&Math.abs(l)<=s.n));
function meter(limit){if(!Number.isSafeInteger(limit)||limit<0||limit>20000000)throw Error("budget-config");return {work:0,left(){return limit-this.work},tick(n=1){if(!Number.isSafeInteger(n)||n<0||n>this.left())throw Error("budget");this.work+=n}}}
function parity(x){let p=0;while(x){p^=1;x&=x-1n}return p}
function localParity(x){let p=0;while(x){p^=1;x&=x-1}return p}
function groups(s,T){const m=new Map();for(let i=0;i<s.clauses.length;i++){const c=s.clauses[i];T.tick(c.length+1);const v=uniq(c.map(l=>Math.abs(l)-1)),k=v.join(",");if(!m.has(k))m.set(k,{v,ids:[]});m.get(k).ids.push(i)}return [...m.values()]}
function truth(s,g,T,independent=false){
 const a=Array(2**g.v.length).fill(true);
 if(!independent){for(let x=0;x<a.length;x++)for(const i of g.ids){const c=s.clauses[i];T.tick(c.length+1);if(!c.some(l=>((x>>g.v.indexOf(Math.abs(l)-1))&1)===Number(l>0))){a[x]=false;break}}}
 else for(const i of g.ids){let m=0,b=0,taut=false;for(const l of s.clauses[i]){T.tick();const z=1<<g.v.indexOf(Math.abs(l)-1);if((m&z)&&Boolean(b&z)!==(l<0))taut=true;m|=z;if(l<0)b|=z}if(!taut)for(let x=0;x<a.length;x++){T.tick();if((x&m)===b)a[x]=false}}
 return a;
}
function insert(P,x,c,T){while(x){T.tick();const k=x.toString(2).length-1;if(!P.has(k)){P.set(k,[x,c]);return true}const [y,z]=P.get(k);x^=y;c^=z}return false}
function express(P,x,T){let c=0n;while(x){T.tick();const p=P.get(x.toString(2).length-1);if(!p)throw Error("basis");x^=p[0];c^=p[1]}return c}
function embed(v,m){let x=0n;for(let i=0;i<v.length;i++)if(m&(1<<i))x|=bit(v[i]);return x}
function signature(x,forms){let k=0;for(let j=0;j<forms.length;j++)k|=localParity(x&forms[j])<<j;return k}
function quotient(a,T){
 const periods=[0];for(let d=1;d<a.length;d++){let ok=true;for(let x=0;x<a.length;x++){T.tick();if(a[x]!==a[x^d]){ok=false;break}}if(ok)periods.push(d)}
 const P=new Map(),forms=[];
 for(let m=1;m<a.length;m++){let ok=true;for(const d of periods){T.tick();if(localParity(m&d)){ok=false;break}}if(ok&&insert(P,BigInt(m),0n,T))forms.push(m)}
 const table=Array(2**forms.length).fill(undefined);
 for(let x=0;x<a.length;x++){T.tick(forms.length+1);const k=signature(x,forms);if(table[k]!==undefined&&table[k]!==a[x])throw Error("quotient");table[k]=a[x]}
 if(table.some(x=>x===undefined))throw Error("quotient");return {forms,table};
}
function factor(coeff,table,T,cells){
 const scope=uniq(coeff.flatMap(bits)),n=2**scope.length;if(n>cells)throw Error("width");
 const local=coeff.map(c=>scope.reduce((m,v,i)=>c&bit(v)?m|(1<<i):m,0)),out=[];
 for(let x=0;x<n;x++){T.tick(local.length+1);out.push(table[signature(x,local)]?"1":null)}
 return {scope,cells:out};
}
function construct(s,T,cells,plain=false){
 const gs=groups(s,T),freq=new Map(),records=[];
 for(const g of gs){const a=truth(s,g,T),q=plain?{forms:g.v.map((_,i)=>1<<i),table:a}:quotient(a,T);const rows=q.forms.map(m=>embed(g.v,m));for(const x of rows){T.tick();freq.set(x,(freq.get(x)||0)+1)}records.push({...g,...q,rows})}
 const P=new Map(),basis=[];const add=x=>{if(insert(P,x,bit(basis.length),T))basis.push(x)};
 if(!plain)for(const [x] of [...freq].sort((a,b)=>b[1]-a[1]||(a[0]<b[0]?-1:a[0]>b[0]?1:0)))add(x);
 for(let i=0;i<s.n;i++)add(bit(i));if(basis.length!==s.n)throw Error("basis");
 const factors=[],proof=[];
 for(const g of records){const c=g.rows.map(x=>express(P,x,T));factors.push(factor(c,g.table,T,cells));proof.push({forms:g.forms,coeff:c.map(String)})}
 return {basis:basis.map(String),groups:proof,source:{kind:"relations",domains:Array(s.n).fill(2),affine:[],factors},stats:{groups:gs.length,originalMax:Math.max(0,...gs.map(g=>g.v.length)),localMax:Math.max(0,...records.map(g=>g.forms.length)),transformedMax:Math.max(0,...factors.map(f=>f.scope.length)),compressed:records.filter(g=>g.forms.length<g.v.length).length}};
}
function reconstruct(s,b,proof,T,cells){
 if(!Array.isArray(b)||b.length!==s.n||!b.every(x=>typeof x==="string"&&/^[1-9][0-9]{0,154}$/.test(x)))return null;
 const basis=b.map(BigInt),P=new Map(),limit=bit(s.n);
 for(let x of basis){if(x>=limit)return null;while(x){T.tick();const k=x&-x;if(!P.has(k)){P.set(k,x);break}x^=P.get(k)}if(!x)return null}
 const gs=groups(s,T);if(!Array.isArray(proof)||proof.length!==gs.length)return null;const factors=[];
 for(let i=0;i<gs.length;i++){const g=gs[i],p=proof[i],a=truth(s,g,T,true);if(!p||!Array.isArray(p.forms)||p.forms.length>g.v.length||p.forms.some(x=>!Number.isInteger(x)||x<1||x>=a.length)||!Array.isArray(p.coeff)||p.coeff.length!==p.forms.length||p.coeff.some(x=>typeof x!=="string"||!/^[1-9][0-9]{0,154}$/.test(x)))return null;
  const coeff=p.coeff.map(BigInt),table=Array(2**p.forms.length).fill(undefined);
  for(let j=0;j<coeff.length;j++){if(coeff[j]>=limit)return null;let x=0n;for(const k of bits(coeff[j])){T.tick();x^=basis[k]}if(x!==embed(g.v,p.forms[j]))return null}
  for(let x=0;x<a.length;x++){T.tick(p.forms.length+1);let k=0;for(let j=0;j<p.forms.length;j++)k+=parity(BigInt(x&p.forms[j]))*2**j;if(table[k]!==undefined&&table[k]!==a[x])return null;table[k]=a[x]}
  if(table.some(x=>x===undefined))return null;
  const scope=uniq(coeff.flatMap(bits)),n=2**scope.length;if(n>cells)return null;
  const out=[];for(let x=0;x<n;x++){T.tick(coeff.length+1);let y=0n;for(let k=0;k<scope.length;k++)if((x>>k)&1)y|=bit(scope[k]);let z=0;for(let k=0;k<coeff.length;k++)z+=parity(y&coeff[k])*2**k;out.push(table[z]?"1":null)}
  factors.push({scope,cells:out});
 }
 return {kind:"relations",domains:Array(s.n).fill(2),affine:[],factors};
}
function run(s,{work=1200000,verification=4000000,cells=65536,plain=false}={}){
 if(!valid(s)||!Number.isInteger(cells)||cells<1||cells>65536)throw Error("input");const T=meter(work),V=meter(verification);let q,formation=0;
 try{q=construct(s,T,cells,plain);formation=T.work;const checked=reconstruct(s,q.basis,q.groups,V,cells);if(!checked||!same(checked,q.source))throw Error("qualification");
  const r=R.run(q.source,"count",{work:T.left(),verification:V.left(),cells});T.tick(r.attempts[0].work);V.tick(r.attempts[0].verificationWork);
  const metrics={producer:T.work,verification:V.work,formation,...q.stats,peak:r.metrics?.peak??null};
  if(r.status!=="exact")return {status:"UNKNOWN",reason:r.attempts[0].status,metrics};
  return {status:"exact",version:"DGN-025-v1",source:bind(s),basis:q.basis,groups:q.groups,receipt:r,count:r.value,metrics};
 }catch(e){if(["budget","width","basis","quotient","qualification"].includes(e.message))return {status:"UNKNOWN",reason:e.message,metrics:{producer:T.work,verification:V.work,formation,...q?.stats}};throw e}
}
function verify(s,r,{verification=12000000,cells=65536,telemetry=null}={}){
 let T;try{T=meter(verification);if(!valid(s)||r?.status!=="exact"||r.version!=="DGN-025-v1"||r.source!==bind(s))return false;const q=reconstruct(s,r.basis,r.groups,T,cells);if(!q)return false;let a={work:0},ok=R.verify(q,"count",r.receipt,T.left(),a,cells);T.tick(a.work);return ok&&r.count===r.receipt.value}catch{return false}finally{if(telemetry&&T)telemetry.work=T.work}
}
return {run,verify};
}
module.exports=makeBasis(require('../../adaptive-interpreter/src/relations.js'));
