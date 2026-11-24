// SG-020: intention-directed interface discovery and checked projected graph refutations.
function makeAuto(G,C){
"use strict";
const bind=s=>JSON.stringify({kind:s.kind,n:s.n,clauses:s.clauses}),key=c=>[...new Set(c)].sort((a,b)=>a-b).join(",");
function verify(s,r,limit=10000000){try{if(r?.source!==bind(s)||r.status!=="proved-unsat"||!Number.isSafeInteger(limit)||limit<0||limit>20000000)return false;let a={work:0};return G.verify(s,r.ground,limit,a)&&r.ground.projection.n>0&&C.verify(r.ground.projection,r.terminal,limit-a.work)}catch{return false}}
function solve(s,{work=5000000,verification=10000000,width=8,pairCap=100000}={}){if(s?.kind!=="cnf"||!Number.isInteger(s.n)||s.n<1||s.n>4096||!Array.isArray(s.clauses)||s.clauses.length>50000||!s.clauses.every(c=>Array.isArray(c)&&c.length<=12&&c.every(l=>Number.isInteger(l)&&l&&Math.abs(l)<=s.n))||!Number.isSafeInteger(work)||work<0||work>20000000)throw Error("source");let source=bind(s),charged=0,attempts=[];
function tick(n=1){if(charged+n>work)throw Error("work");charged+=n}
try{let K=new Set();for(let c of s.clauses){tick(c.length+1);K.add(key(c))}
let groups=new Map();for(let c0 of s.clauses){tick();let c=[...new Set(c0)];if(c.length<2||c.length>8||c.some(l=>l<=0))continue;let yes=true;for(let i=0;i<c.length;i++)for(let j=i+1;j<c.length;j++){tick();if(!K.has(key([-c[i],-c[j]])))yes=false}if(yes){let v=groups.get(c.length)||new Set();c.forEach(x=>v.add(x));groups.set(c.length,v)}}
for(let [k,S] of [...groups].sort((a,b)=>b[1].size-a[1].size||a[0]-b[0])){let V=[...S].sort((a,b)=>a-b);if(V.length===s.n||V.length<3*k)continue;let g=G.prepare(s,V,{work:work-charged,verification,width,pairCap});tick(g.metrics?.work??0);let a={colors:k,interfaceSize:V.length,projection:g.status,reason:g.reason??null,projectionWork:g.metrics?.work??0};attempts.push(a);if(g.status!=="exact"||g.projection.clauses.length>50000||!g.projection.n)continue;let q=C.solve(g.projection,{width:1,colors:k,work:work-charged,verification,residualWork:0});tick(q.metrics.work);a.terminal=q.status;a.terminalWork=q.metrics.work;if(q.status==="proved-unsat"){let r={source,status:"proved-unsat",ground:g,terminal:q,attempts,metrics:{work:charged}};if(verify(s,r,verification))return r;a.reason="verification-refused"}}
return {source,status:"UNKNOWN",reason:"interface-discovery-unclosed",attempts,metrics:{work:charged}}
}catch(e){if(e.message==="work")return {source,status:"UNKNOWN",reason:"work",attempts,metrics:{work:charged}};throw e}}
return {solve,verify}
}
module.exports=makeAuto(require('./implication_ground.js'),require('./proof_composer.js'));
