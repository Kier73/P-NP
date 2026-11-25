// DGN-019: prospective quotient frontier formation.
function makePlanner(F,D){
"use strict";
const copy=x=>JSON.parse(JSON.stringify(x)),bind=s=>JSON.stringify({kind:s.kind,n:s.n,clauses:s.clauses}),same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const valid=s=>s?.kind==="cnf"&&Number.isInteger(s.n)&&s.n>=1&&s.n<=512&&Array.isArray(s.clauses)&&s.clauses.length<=4088&&s.clauses.every(c=>Array.isArray(c)&&c.length<=8&&c.every(l=>Number.isInteger(l)&&l&&Math.abs(l)<=s.n));
function meter(limit){if(!Number.isSafeInteger(limit)||limit<0||limit>20000000)throw Error("budget-config");return {work:0,left(){return limit-this.work},tick(n=1){if(n>this.left())throw Error("budget");this.work+=n}}}
const canon=a=>[...new Set(a)].sort((a,b)=>a-b);
function options(s,T){
 const occurrence=Array(s.n+1).fill(0),paired=Array(s.n+1).fill(0),seen=new Map();
 for(const c of s.clauses){T.tick(c.length+1);let a=canon(c);if(a.some(l=>a.includes(-l)))continue;
  for(const l of a){T.tick(a.length+1);let v=Math.abs(l),k=JSON.stringify([v,a.filter(x=>x!==l)]),mask=seen.get(k)||0,b=l>0?2:1;occurrence[v]++;if(!(mask&b)&&(mask|(b))===3)paired[v]++;seen.set(k,mask|b)}
 }
 const ids=Array.from({length:s.n},(_,i)=>i+1),degree=ids.slice().sort((a,b)=>occurrence[b]-occurrence[a]||a-b);
 const selectors=ids.filter(v=>!occurrence[v]||paired[v]*2===occurrence[v]).sort((a,b)=>paired[b]-paired[a]||a-b);
 const out=[[]],keys=new Set(["[]"]);
 for(const list of [selectors,degree])for(let k=1;k<=Math.min(3,list.length);k++){T.tick(k);let K=list.slice(0,k).sort((a,b)=>a-b),key=JSON.stringify(K);if(!keys.has(key)){keys.add(key);out.push(K)}}
 return out;
}
function inspect(s,K,T,independent=false){
 const map=new Map(),groups=[];
 for(let lane=0;lane<2**K.length;lane++){
  const p=F.preview(s,K,lane,{work:T.left(),independent});T.tick(p.work);if(p.status!=="exact")throw Error("budget");T.tick();
  const key=bind(p.source);let g=map.get(key);if(g===undefined){g={representative:lane,lanes:[],source:p.source};map.set(key,g);groups.push(g)}g.lanes.push(lane);
 }
 return groups;
}
function plan(s,{work=100000}={}){
 if(!valid(s))throw Error("source");const T=meter(work),candidates=[];
 try{for(const K of options(s,T)){
  const groups=inspect(s,K,T);let score=0;for(const g of groups){let size=g.source.n;for(const c of g.source.clauses){T.tick(c.length+1);size+=c.length+1}score+=size*g.source.n}
  candidates.push({coordinates:K,distinct:groups.length,lanes:2**K.length,score});
 }
 const eligible=candidates.filter(c=>!c.coordinates.length||c.distinct<c.lanes);
 eligible.sort((a,b)=>a.score-b.score||a.distinct-b.distinct||a.coordinates.length-b.coordinates.length);
 return {status:"exact",selected:eligible[0],candidates,work:T.work};
 }catch(e){if(e.message==="budget")return {status:"UNKNOWN",reason:"planning-budget",work:T.work,candidates};throw e}
}
function run(s,{work=1200000,verification=4000000,planning=100000,fixed=null}={}){
 if(!valid(s))throw Error("source");const T=meter(work),V=meter(verification);let p=null;
 try{
 if(fixed===null){p=plan(s,{work:Math.min(planning,T.left())});T.tick(p.work);if(p.status!=="exact")return {status:"UNKNOWN",reason:p.reason,metrics:{producer:T.work,verification:0},plan:p}}
 else p={status:"exact",selected:{coordinates:fixed},work:0,candidates:[]};
 const K=p.selected.coordinates,groups=inspect(s,K,T),hosts=[{id:"alpha",modes:["residual-dense"]},{id:"beta",modes:["residual-dense"]}];
 // The receiver verifies each group map before scheduling. The exact
 // residual equality, not the planning score, supplies multiplicity.
 const checked=inspect(s,K,V,true);if(!same(groups,checked))throw Error("qualification");
 const f=F.open(s,K,{work:T.left(),verification:V.left(),hosts});
 for(let i=0;i<groups.length;i++){
  const a=f.snapshot(),left=groups.length-i,w=Math.floor((T.left()-a.metrics.producer)/left),v=Math.floor((V.left()-a.metrics.verification)/(2*left));
  if(w>0&&v>0)f.run(groups[i].representative,i%2?"beta":"alpha","residual-dense",w,v);
 }
 const frontier=f.snapshot();T.tick(frontier.metrics.producer);V.tick(frontier.metrics.verification);
 let lower=0n,covered=0;
 for(const g of groups){const r=frontier.receipts.find(x=>x.request.lane===g.representative);if(r){lower+=BigInt(r.count)*BigInt(g.lanes.length);covered+=g.lanes.length}}
 return {version:"DGN-019-v1",source:bind(s),status:covered===2**K.length?"exact":"UNKNOWN",count:covered===2**K.length?String(lower):null,lowerBound:String(lower),covered,plan:p,groups:groups.map(({representative,lanes})=>({representative,lanes})),frontier,metrics:{producer:T.work,verification:V.work,planning:p.work,distinct:groups.length,lanes:2**K.length,executed:frontier.metrics.attempts.length}};
 }catch(e){if(["budget","qualification"].includes(e.message))return {status:"UNKNOWN",reason:e.message,metrics:{producer:T.work,verification:V.work},plan:p};throw e}
}
function verify(s,r,{verification=12000000,telemetry=null}={}){
 let V;try{V=meter(verification);if(!valid(s)||r?.version!=="DGN-019-v1"||r.source!==bind(s)||!Array.isArray(r.groups))return false;
 const K=r.frontier?.frontier?.coordinates;if(!Array.isArray(K)||K.length>3)return false;
 const g=inspect(s,K,V,true);
 if(!same(r.groups,g.map(({representative,lanes})=>({representative,lanes}))))return false;
 const a={work:0},ok=F.verify(s,r.frontier,{verification:V.left(),telemetry:a});V.tick(a.work);if(!ok)return false;
 let lower=0n,covered=0;const reps=new Map(g.map(x=>[x.representative,x.lanes.length]));
 for(const x of r.frontier.receipts){V.tick();const k=reps.get(x.request.lane);if(!k||x.request.mode!=="residual-dense")return false;lower+=BigInt(k)*BigInt(x.count);covered+=k}
 const complete=covered===2**K.length;
 return r.status===(complete?"exact":"UNKNOWN")&&r.count===(complete?String(lower):null)&&r.lowerBound===String(lower)&&r.covered===covered;
 }catch{return false}finally{if(telemetry&&V)telemetry.work=V.work}
}
return {plan,run,verify};
}
module.exports=makePlanner(require('./candidate_fabric.js'),require('../../adaptive-interpreter/src/dense_count.js'));
