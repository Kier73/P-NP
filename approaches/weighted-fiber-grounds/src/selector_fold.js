// DGN-020: qualify a symbolic family of equal residual lanes without enumerating lanes.
function makeFold(D){
"use strict";
const bind=s=>JSON.stringify({kind:s.kind,n:s.n,clauses:s.clauses}),same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),canon=c=>[...new Set(c)].sort((a,b)=>a-b),key=c=>JSON.stringify(c);
const valid=s=>s?.kind==="cnf"&&Number.isInteger(s.n)&&s.n>=1&&s.n<=512&&Array.isArray(s.clauses)&&s.clauses.length<=4088&&s.clauses.every(c=>Array.isArray(c)&&c.length<=8&&c.every(l=>Number.isInteger(l)&&l!==0&&Math.abs(l)<=s.n));
function meter(limit){if(!Number.isSafeInteger(limit)||limit<0||limit>20000000)throw Error("budget-config");return {work:0,left(){return limit-this.work},tick(n=1){if(n>this.left())throw Error("budget");this.work+=n}}}
function normalize(C,T){const M=new Map();for(const c of C){T.tick(c.length+1);const a=canon(c);if(!a.some(l=>a.includes(-l)))M.set(key(a),a)}return M}
function compact(s,C,removed,T){const V=[];for(let i=1;i<=s.n;i++){T.tick();if(!removed.has(i))V.push(i)}const m=new Map(V.map((v,i)=>[v,i+1])),clauses=[];for(const c of C.values()){T.tick(c.length+1);clauses.push(c.map(l=>Math.sign(l)*m.get(Math.abs(l))))}clauses.sort((a,b)=>a.length-b.length||(key(a)<key(b)?-1:key(a)>key(b)?1:0));if(!V.length)clauses.push([1]);return {kind:"cnf",n:Math.max(1,V.length),clauses}}
function discover(s,T,maxPasses){
 const C=normalize(s.clauses,T),removed=new Set(),steps=[];
 for(let pass=0;pass<maxPasses;pass++){
  const occ=Array.from({length:s.n+1},()=>[]);for(const c of C.values())for(const l of c){T.tick();occ[Math.abs(l)].push(c)}
  let changed=false;
  for(let v=1;v<=s.n;v++){
   T.tick();if(removed.has(v))continue;
   // The incidence index is a conservative snapshot. Earlier eliminations
   // may have changed it, so revisit only the next pass.
   const cs=occ[v];if(cs.some(c=>!C.has(key(c))))continue;
   let paired=true;const base=new Map();
   for(const c of cs){T.tick(c.length+1);const l=c.includes(v)?v:-v,r=canon(c.map(x=>x===l?-l:x));if(!C.has(key(r))){paired=false;break}let a=c.filter(x=>Math.abs(x)!==v);base.set(key(a),a)}
   if(!paired)continue;
   for(const c of cs){T.tick();C.delete(key(c))}
   for(const [k,c] of base){T.tick(c.length+1);C.set(k,c)}
   // New clauses may affect other incidence sets. Restart the pass after a
   // nonempty elimination; empty variables can be removed together.
   steps.push(v);removed.add(v);changed=true;if(cs.length)break;
  }
  if(!changed)break;
 }
 return {steps,source:compact(s,C,removed,T),scale:String(1n<<BigInt(steps.length))};
}
function reconstruct(s,steps,T){
 if(!Array.isArray(steps)||steps.length>s.n)return null;
 const C=normalize(s.clauses,T),removed=new Set();
 for(const v of steps){
  T.tick();if(!Number.isInteger(v)||v<1||v>s.n||removed.has(v))return null;
  const positive=new Map(),negative=new Map(),ids=[];
  // Independent check scans the entire current clause set and compares
  // both conditional clause sets, rather than relying on incidence.
  for(const [k,c] of C){T.tick(c.length+1);if(c.includes(v)||c.includes(-v)){let a=c.filter(x=>Math.abs(x)!==v);(c.includes(v)?positive:negative).set(key(a),a);ids.push(k)}}
  if(positive.size!==negative.size)return null;
  for(const k of positive.keys()){T.tick();if(!negative.has(k))return null}
  for(const k of ids){T.tick();C.delete(k)}
  for(const [k,c] of positive){T.tick(c.length+1);C.set(k,c)}
  removed.add(v);
 }
 return {steps:steps.slice(),source:compact(s,C,removed,T),scale:String(1n<<BigInt(steps.length))};
}
function run(s,{work=1200000,verification=4000000,discovery=100000,maxPasses=8}={}){
 if(!valid(s)||!Number.isInteger(maxPasses)||maxPasses<0||maxPasses>32)throw Error("input");
 const T=meter(work),V=meter(verification),Q=meter(Math.min(discovery,work));let g=null;
 try{try{g=discover(s,Q,maxPasses)}finally{T.tick(Q.work)}
 const c=reconstruct(s,g.steps,V);if(!same(g,c))throw Error("qualification");
 const r=D.solve(g.source,{work:T.left(),verification:V.left()});T.tick(r.metrics?.work??0);V.tick(r.verificationWork??0);
 if(r.status!=="exact")return {status:"UNKNOWN",reason:r.reason,metrics:{producer:T.work,verification:V.work,discovery:Q.work,eliminated:g.steps.length}};
 return {status:"exact",version:"DGN-020-v1",source:bind(s),ground:g,receipt:r,count:String(BigInt(g.scale)*BigInt(r.count)),metrics:{producer:T.work,verification:V.work,discovery:Q.work,eliminated:g.steps.length,residualN:g.source.n}};
 }catch(e){if(["budget","qualification"].includes(e.message))return {status:"UNKNOWN",reason:e.message,metrics:{producer:T.work,verification:V.work,discovery:Q.work,eliminated:g?.steps.length??0}};throw e}
}
function verify(s,r,{verification=12000000,telemetry=null}={}){
 let V;try{V=meter(verification);if(!valid(s)||r?.version!=="DGN-020-v1"||r.status!=="exact"||r.source!==bind(s))return false;
 const g=reconstruct(s,r.ground?.steps,V);if(!g||!same(g,r.ground))return false;const a={work:0},ok=D.verify(g.source,r.receipt,V.left(),a);V.tick(a.work);return ok&&r.count===String(BigInt(g.scale)*BigInt(r.receipt.count));
 }catch{return false}finally{if(telemetry&&V)telemetry.work=V.work}
}
return {run,verify};
}
module.exports=makeFold(require('../../adaptive-interpreter/src/dense_count.js'));
