// DGN-011: exact affine hulls within nonlinear relations.
function makeHull(R,overlap){
"use strict";
const version=overlap?"DGN-012-v1":"DGN-011-v1";
const bind=s=>JSON.stringify({kind:s.kind,n:s.n,clauses:s.clauses}),same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),scope=c=>[...new Set(c.map(l=>Math.abs(l)-1))].sort((a,b)=>a-b),par=x=>{let p=0;while(x){p^=1;x&=x-1}return p};
const valid=s=>s?.kind==="cnf"&&Number.isInteger(s.n)&&s.n>=1&&s.n<=512&&Array.isArray(s.clauses)&&s.clauses.length<=4096&&s.clauses.every(c=>Array.isArray(c)&&c.length<=8&&c.every(l=>Number.isInteger(l)&&l!==0&&Math.abs(l)<=s.n));
function meter(limit){if(!Number.isSafeInteger(limit)||limit<0||limit>20000000)throw Error("budget-config");return {work:0,left(){return limit-this.work},tick(n=1){if(this.work+n>limit)throw Error("budget");this.work+=n}}}
function truth(s,v,ids,T,checker=false){
 let a=Array(2**v.length).fill(true);
 if(!checker){for(let x=0;x<a.length;x++)for(const id of ids){const c=s.clauses[id];T.tick(c.length+1);if(!c.some(l=>((x>>v.indexOf(Math.abs(l)-1))&1)===Number(l>0))){a[x]=false;break}}}
 else{for(const id of ids){let mask=0,target=0,taut=false;for(const l of s.clauses[id]){T.tick();let j=v.indexOf(Math.abs(l)-1);if(j<0)throw Error("scope");let b=1<<j;if(mask&b&&Boolean(target&b)!==(l<0)){taut=true;break}mask|=b;if(l<0)target|=b}if(!taut)for(let x=0;x<a.length;x++){T.tick();if((x&mask)===target)a[x]=false}}}
 return a;
}
function hull(a,w,T){
 const allowed=a.flatMap((v,i)=>v?[i]:[]);if(!allowed.length)return {empty:true,rows:[],exact:false};
 // Rank-reduce differences; nullspace of their row span gives all affine invariants.
 let p=Array(w).fill(0);for(const x of allowed){let d=x^allowed[0];for(let i=w-1;i>=0&&d;i--){T.tick();if(!(d&(1<<i)))continue;if(p[i])d^=p[i];else{p[i]=d;break}}}
 let rows=[];for(let i=0;i<w;i++)if(!p[i]){let m=1<<i;for(let j=0;j<w;j++)if(p[j]){T.tick();if(par(p[j]&m))m^=1<<j}rows.push({mask:m,rhs:par(m&allowed[0])})}
 return {empty:false,rows,exact:allowed.length===2**p.filter(Boolean).length};
}

// Overlap discovery is separate from ownership: learned equations are
// consequences of original clauses, never replacements for their factors.
function learn(s,groups,T){
 const scopes=groups.map(g=>scope(s.clauses[g.ids[0]])),inc=new Map(),seen=new Set(),extra=[],eqs=new Set();
 for(let i=0;i<scopes.length;i++)for(const v of scopes[i]){T.tick();if(!inc.has(v))inc.set(v,[]);inc.get(v).push(i)}
 for(let i=0;i<groups.length;i++){
  const neighbors=new Map();for(const v of scopes[i])for(const j of inc.get(v)){T.tick();if(j>i)neighbors.set(j,(neighbors.get(j)||0)+1)}
  for(const [j,shared] of neighbors){T.tick();if(shared<2)continue;
   const v=[...new Set([...scopes[i],...scopes[j]])].sort((a,b)=>a-b);if(v.length>5)continue;
   const ids=[...groups[i].ids,...groups[j].ids].sort((a,b)=>a-b),key=ids.join(",");if(seen.has(key))continue;seen.add(key);
   if(seen.size>8192)throw Error("shape");
   const a=truth(s,v,ids,T),h=hull(a,v.length,T);
   if(h.empty){extra.push({scope:v,ids,rows:[],empty:true});return extra}
   const rows=[];for(const e of h.rows){T.tick();const k=JSON.stringify([v.filter((_,p)=>e.mask&(1<<p)),e.rhs]);if(!eqs.has(k)){eqs.add(k);rows.push(e)}}
   if(rows.length)extra.push({scope:v,ids,rows,empty:false});
  }
 }
 return extra;
}
function appendExtra(s,extra,q,T,checker){
 if(!Array.isArray(extra)||extra.length>8192)return false;
 for(const g of extra){
  if(!Array.isArray(g.scope)||g.scope.length>5||!g.scope.every((x,i)=>Number.isInteger(x)&&x>=0&&x<s.n&&(!i||x>g.scope[i-1]))||!Array.isArray(g.ids)||!g.ids.length||!g.ids.every((id,i)=>Number.isInteger(id)&&id>=0&&id<s.clauses.length&&(!i||id>g.ids[i-1]))||!Array.isArray(g.rows)||g.rows.length>g.scope.length||typeof g.empty!=="boolean")return false;
  const v=g.scope;for(const id of g.ids){T.tick(s.clauses[id].length+1);if(s.clauses[id].some(l=>!v.includes(Math.abs(l)-1)))return false}
  if(g.empty){if(g.rows.length||checker&&truth(s,v,g.ids,T,true).some(Boolean))return false;q.affine.push({vars:[],rhs:1});continue}
  if(g.rows.some(e=>!Number.isInteger(e.mask)||e.mask<=0||e.mask>=2**v.length||![0,1].includes(e.rhs)))return false;
  if(checker){const a=truth(s,v,g.ids,T,true);for(let x=0;x<a.length;x++)if(a[x])for(const e of g.rows){T.tick();if(par(x&e.mask)!==e.rhs)return false}}
  for(const e of g.rows)q.affine.push({vars:v.filter((_,j)=>e.mask&(1<<j)),rhs:e.rhs});
 }
 return q.affine.length<=2048;
}

function construct(s,T){
 let map=new Map();for(let i=0;i<s.clauses.length;i++){let v=scope(s.clauses[i]),k=v.join(",");T.tick(s.clauses[i].length+1);if(!map.has(k))map.set(k,{v,ids:[]});map.get(k).ids.push(i)}
 let groups=[],affine=[],factors=[],nonlinearHulls=0;
 for(const {v,ids} of map.values()){
  let a=truth(s,v,ids,T),h=hull(a,v.length,T);
  const g={ids,rows:h.rows,empty:h.empty,retain:!h.empty&&!h.exact};groups.push(g);
  if(h.empty)affine.push({vars:[],rhs:1});
  else{for(const e of h.rows)affine.push({vars:v.filter((_,j)=>e.mask&(1<<j)),rhs:e.rhs});
   if(g.retain){factors.push({scope:v,cells:a.map(x=>x?"1":null)});if(h.rows.length)nonlinearHulls++}}
 }
 if(affine.length>2048||factors.length>4096)throw Error("shape");
 return {groups,source:{kind:"relations",domains:Array(s.n).fill(2),affine,factors},nonlinearHulls};
}
function reconstruct(s,groups,T){
 if(!Array.isArray(groups)||groups.length>s.clauses.length)return null;
 const seen=new Set(),affine=[],factors=[];
 for(const g of groups){if(!Array.isArray(g.ids)||!g.ids.length||!Array.isArray(g.rows)||typeof g.empty!=="boolean"||typeof g.retain!=="boolean")return null;
  for(const id of g.ids){T.tick();if(!Number.isInteger(id)||id<0||id>=s.clauses.length||seen.has(id))return null;seen.add(id)}
  const v=scope(s.clauses[g.ids[0]]);if(g.ids.some(id=>!same(scope(s.clauses[id]),v))||g.rows.length>v.length)return null;
  const a=truth(s,v,g.ids,T,true);
  if(g.empty){if(a.some(Boolean)||g.rows.length||g.retain)return null;affine.push({vars:[],rhs:1});continue}
  if(!a.some(Boolean))return null;
  for(const e of g.rows){if(!Number.isInteger(e.mask)||e.mask<=0||e.mask>=2**v.length||![0,1].includes(e.rhs))return null}
  for(let x=0;x<a.length;x++){let matches=true;for(const e of g.rows){T.tick();if(par(x&e.mask)!==e.rhs)matches=false}
   if(a[x]&&!matches||!g.retain&&a[x]!==matches)return null}
  for(const e of g.rows)affine.push({vars:v.filter((_,j)=>e.mask&(1<<j)),rhs:e.rhs});
  if(g.retain)factors.push({scope:v,cells:a.map(x=>x?"1":null)});
 }
 if(seen.size!==s.clauses.length||affine.length>2048||factors.length>4096)return null;
 return {kind:"relations",domains:Array(s.n).fill(2),affine,factors};
}
function verify(s,r,{verification=1200000,cells=65536,telemetry=null}={}){
 let V;try{V=meter(verification);if(!valid(s)||r?.status!=="exact"||r.version!==version||r.source!==bind(s)||r.count!==r.receipt?.value||!Number.isInteger(cells)||cells<1||cells>65536)return false;
 const q=reconstruct(s,r.groups,V);if(!q||overlap&&!appendExtra(s,r.extra,q,V,true))return false;let a={work:0};let ok=R.verify(q,"count",r.receipt,V.left(),a,cells);V.tick(a.work);return ok;
 }catch{return false}finally{if(telemetry&&V)telemetry.work=V.work}
}
function run(s,{work=600000,verification=1200000,cells=65536}={}){
 if(!valid(s)||!Number.isInteger(cells)||cells<1||cells>65536)throw Error("input");const T=meter(work),V=meter(verification);let stats={};
 try{const q=construct(s,T),extra=overlap?learn(s,q.groups,T):null;if(overlap&&!appendExtra(s,extra,q.source,T,false))throw Error("shape");stats={groups:q.groups.length,affine:q.source.affine.length,nonlinearHulls:q.nonlinearHulls,residualFactors:q.source.factors.length,...(overlap?{overlapGroups:extra.length}: {})};
 const a={work:0};const g=R.run(q.source,"count",{work:T.left(),verification:Math.floor(V.left()/2),cells});T.tick(g.attempts[0].work);V.tick(g.attempts[0].verificationWork);
 if(g.status!=="exact")return {status:"UNKNOWN",reason:g.attempts[0].status,metrics:{producer:T.work,verification:V.work,...stats}};
 const r={status:"exact",version,source:bind(s),groups:q.groups,...(overlap?{extra}:{}),receipt:g,count:g.value};
 let ok=verify(s,r,{verification:V.left(),cells,telemetry:a});V.tick(a.work);if(!ok)return {status:"UNKNOWN",reason:"verification-refused",metrics:{producer:T.work,verification:V.work,...stats}};
 return {...r,metrics:{producer:T.work,verification:V.work,...stats,free:g.metrics.free,contradiction:!!g.proof.chart.contradiction}};
 }catch(e){if(["budget","shape"].includes(e.message))return {status:"UNKNOWN",reason:e.message,metrics:{producer:T.work,verification:V.work,...stats}};throw e}
}
return {run,verify};
}
const R=require('../../adaptive-interpreter/src/relations.js');
module.exports=makeHull(R);
module.exports.overlap=makeHull(R,true);
