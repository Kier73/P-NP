// DGN-005: conditional source-certified heterogeneous counting and weighted contraction.
function makeComposition(P,M,R){
"use strict";
const bind=s=>JSON.stringify({kind:s.kind,n:s.n,clauses:s.clauses});
const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const sorted=a=>[...new Set(a)].sort((a,b)=>a-b);
const valid=s=>s?.kind==="cnf"&&Number.isInteger(s.n)&&s.n>=1&&s.n<=512&&Array.isArray(s.clauses)&&s.clauses.length<=4096&&s.clauses.every(c=>Array.isArray(c)&&c.length<=12&&c.every(l=>Number.isInteger(l)&&l!==0&&Math.abs(l)<=s.n));
const iface=(s,K)=>Array.isArray(K)&&K.every((v,i)=>Number.isInteger(v)&&v>=1&&v<=s.n&&(!i||K[i-1]<v));
const integer=x=>typeof x==="string"&&/^(0|[1-9][0-9]*)$/.test(x);
function meter(limit){if(!Number.isSafeInteger(limit)||limit<0||limit>20000000)throw Error("budget");return {work:0,remaining(){return limit-this.work},tick(n=1){if(this.work+n>limit)throw Error("budget");this.work+=n}}}
function partition(s,K,T){
 const keep=new Set(K),parent=Array.from({length:s.n+1},(_,i)=>i);
 function root(v){while(parent[v]!==v){T.tick();parent[v]=parent[parent[v]];v=parent[v]}return v}
 const scopes=s.clauses.map(c=>{T.tick(c.length+1);return sorted(c.map(Math.abs).filter(v=>!keep.has(v)))});
 for(const q of scopes)for(const v of q.slice(1)){T.tick();parent[root(v)]=root(q[0])}
 const rest=[],groups=new Map();for(let v=1;v<=s.n;v++){T.tick();if(keep.has(v))continue;let k=root(v);if(!groups.has(k))groups.set(k,{hidden:[],ids:[]});groups.get(k).hidden.push(v)}
 scopes.forEach((q,i)=>{T.tick();if(q.length)groups.get(root(q[0])).ids.push(i);else rest.push(i)});
 return {rest,groups:[...groups.values()].sort((a,b)=>a.hidden[0]-b.hidden[0])};
}
function boundary(s,g,T){const H=new Set(g.hidden),a=[];for(const i of g.ids)for(const l of s.clauses[i]){T.tick();if(!H.has(Math.abs(l)))a.push(Math.abs(l))}return sorted(a)}
function restrict(s,g,x,T){
 const H=new Map(g.hidden.map((v,i)=>[v,i+1])),K=new Map(g.interface.map((v,i)=>[v,(x>>i)&1])),clauses=[];
 for(const id of g.ids){const c=s.clauses[id];T.tick(c.length+1);if(c.some(l=>K.get(Math.abs(l))===Number(l>0)))continue;clauses.push(c.filter(l=>H.has(Math.abs(l))).map(l=>Math.sign(l)*H.get(Math.abs(l))))}
 return {kind:"cnf",n:g.hidden.length,clauses};
}
function brute(s,T){let count=0;for(let x=0;x<2**s.n;x++){T.tick();let yes=true;for(const c of s.clauses){T.tick(c.length+1);if(!c.some(l=>((x>>(Math.abs(l)-1))&1)===Number(l>0))){yes=false;break}}if(yes)count++}return String(count)}
function bruteCheck(s,T){let count=0,assignment=Array(s.n+1);function visit(i){T.tick();if(i<=s.n){assignment[i]=0;visit(i+1);assignment[i]=1;visit(i+1);return}for(const c of s.clauses){T.tick(c.length+1);if(!c.some(l=>assignment[Math.abs(l)]===Number(l>0)))return}count++}visit(1);return String(count)}
function select(s,T){let scopes=new Map();for(const c of s.clauses){T.tick(c.length+1);let k=sorted(c.map(Math.abs)).join(",");scopes.set(k,(scopes.get(k)||0)+1)}let multi=[...scopes.values()].filter(x=>x>1).length;return multi>0&&multi<scopes.size?["mixed","portfolio"]:["portfolio","mixed"]}
function costs(r,mode,T,V){
 const a=r.attempts||[];for(const q of a)T.tick(q.work||0);
 // The mixed wrapper reports outer verification (including inner replay) plus
 // inner production's separate verification. Conservatively sum all reported work.
 for(const q of a)V.tick(q.verificationWork||0);
}
function local(s,T,V,width,attempts){
 if(s.n<=4){const count=brute(s,T);if(bruteCheck(s,V)!==count)throw Error("internal count");return {mode:"finite",count}}
 for(const mode of select(s,T)){
  const t=T.work,v=V.work;const backend=mode==="mixed"?M:P;
  const receipt=backend.run(s,"count",{work:T.remaining(),verification:V.remaining(),width,cells:2**width});
  costs(receipt,mode,T,V);attempts.push({mode,method:receipt.method??null,status:receipt.status,work:T.work-t,verification:V.work-v});
  if(receipt.status==="exact"&&integer(receipt.value))return {mode,count:receipt.value,receipt};
  if(!T.remaining()||!V.remaining())break;
 }
 throw Error("child-refused");
}
function checkLocal(s,row,V,width){
 if(!integer(row?.count))return false;
 if(row.mode==="finite")return s.n<=4&&bruteCheck(s,V)===row.count;
 if(!["mixed","portfolio"].includes(row.mode)||row.receipt?.value!==row.count||row.receipt?.status!=="exact")return false;
 const audit={work:0},backend=row.mode==="mixed"?M:P;
 const ok=row.mode==="mixed"?backend.verify(s,"count",row.receipt,V.remaining(),audit,2**width):backend.verify(s,"count",row.receipt,V.remaining(),audit);
 V.tick(audit.work);return ok;
}
function gcd(a,b,T){while(b){T.tick();[a,b]=[b,a%b]}return a}
function residual(s,r,T){
 const map=new Map(r.interface.map((v,i)=>[v,i])),factors=[];let scale=1n;
 for(const g of r.groups){
  let d=0n;for(const row of g.rows){T.tick();d=gcd(d,BigInt(row.count),T)}
  if(d===0n)d=1n;
  scale*=d;let cells=g.rows.map(row=>{T.tick();let z=BigInt(row.count)/d;if(z===0n)return null;let a=String(z);if(a.length>40)throw Error("weight-width");return a});
  factors.push({scope:g.interface.map(v=>map.get(v)),cells});
 }
 for(const id of r.rest){let c=s.clauses[id],scope=sorted(c.map(l=>map.get(Math.abs(l)))),p=new Map(scope.map((v,i)=>[v,i])),cells=[];
  for(let x=0;x<2**scope.length;x++){T.tick(c.length+1);cells.push(c.some(l=>((x>>p.get(map.get(Math.abs(l))))&1)===Number(l>0))?"1":null)}factors.push({scope,cells});
 }
 if(!r.interface.length){T.tick(3);factors.push({scope:[0],cells:["1",null]})}
 if(factors.length>4096)throw Error("factor-count");
 return {scale:String(scale),source:{kind:"relations",domains:Array(Math.max(1,r.interface.length)).fill(2),affine:[],factors}};
}
function verify(s,r,{verification=10000000,width=16}={}){
 const V=meter(verification);try{
 if(!valid(s)||!Number.isInteger(width)||width<1||width>16||r?.version!=="DGN-005-v1"||r.status!=="exact"||r.source!==bind(s)||!integer(r.count)||!iface(s,r.interface)||!Array.isArray(r.rest)||!Array.isArray(r.groups)||r.groups.length>s.n)return false;
 const K=new Set(r.interface),owned=new Set(),used=new Set();
 function claim(i){V.tick();if(!Number.isInteger(i)||i<0||i>=s.clauses.length||used.has(i))throw Error("coverage");used.add(i)}
 for(const i of r.rest){claim(i);V.tick(s.clauses[i].length);if(s.clauses[i].some(l=>!K.has(Math.abs(l))))return false}
 for(const g of r.groups){
  if(!iface(s,g.hidden)||!g.hidden.length||!Array.isArray(g.ids)||!iface(s,g.interface)||g.interface.length>10||g.interface.some(v=>!K.has(v)))return false;
  let H=new Set(g.hidden);for(const v of H){V.tick();if(K.has(v)||owned.has(v))return false;owned.add(v)}
  for(const i of g.ids){claim(i);let q=s.clauses[i].map(Math.abs);V.tick(q.length);if(!q.some(v=>H.has(v))||q.some(v=>!K.has(v)&&!H.has(v)))return false}
  if(!same(boundary(s,g,V),g.interface)||!Array.isArray(g.rows)||g.rows.length!==2**g.interface.length)return false;
  for(let x=0;x<g.rows.length;x++){V.tick();if(!checkLocal(restrict(s,g,x,V),g.rows[x],V,width))return false}
 }
 if(owned.size+K.size!==s.n||used.size!==s.clauses.length)return false;
 const a=residual(s,r,V),audit={work:0};
 if(a.scale!==r.scale||!integer(r.residual?.value)||r.count!==String(BigInt(a.scale)*BigInt(r.residual.value)))return false;
 return R.verify(a.source,"partition",r.residual,V.remaining(),audit,2**width);
 }catch{return false}
}
function run(s,K,{work=5000000,verification=10000000,width=16,boundaryCap=8}={}){
 if(!valid(s)||!iface(s,K)||!Number.isInteger(width)||width<1||width>16||!Number.isInteger(boundaryCap)||boundaryCap<0||boundaryCap>10)throw Error("input");
 const T=meter(work),V=meter(verification),attempts=[];let completed=0;
 try{
 const p=partition(s,K,T),groups=[];
 for(const g of p.groups){
  const q={...g,interface:boundary(s,g,T),rows:[]};if(q.interface.length>boundaryCap)throw Error("boundary");
  for(let x=0;x<2**q.interface.length;x++){T.tick();q.rows.push(local(restrict(s,q,x,T),T,V,width,attempts))}groups.push(q);completed++;
 }
 const r={version:"DGN-005-v1",status:"exact",source:bind(s),interface:K.slice(),rest:p.rest,groups};
 const a=residual(s,r,T);r.scale=a.scale;r.residual=R.run(a.source,"partition",{work:T.remaining(),verification:V.remaining(),cells:2**width});costs(r.residual,"relations",T,V);
 if(r.residual.status!=="exact")throw Error("residual-refused");
 r.count=String(BigInt(r.scale)*BigInt(r.residual.value));
 return {...r,metrics:{producerWork:T.work,verificationWork:V.work,attempts,completed,rows:groups.reduce((n,g)=>n+g.rows.length,0)}};
 }catch(e){if(!["budget","boundary","child-refused","residual-refused","weight-width","factor-count"].includes(e.message))throw e;return {status:"UNKNOWN",reason:e.message,metrics:{producerWork:T.work,verificationWork:V.work,attempts,completed}}}
}
return {run,verify};
}
module.exports=makeComposition(require('../../adaptive-interpreter/src/portfolio.js'),require('../../adaptive-interpreter/src/mixed.js'),require('../../adaptive-interpreter/src/relations.js'));
