// SG-020: exact bounded existential projection and reusable interface Grounds.
function makeGround(){
"use strict";
const ok=(b,m)=>{if(!b)throw Error(m)},same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),canon=c=>[...new Set(c)].sort((a,b)=>a-b),key=c=>c.join(","),taut=c=>c.some(l=>c.includes(-l)),bind=s=>JSON.stringify({kind:s.kind,n:s.n,clauses:s.clauses});
const valid=s=>s?.kind==="cnf"&&Number.isInteger(s.n)&&s.n>=1&&s.n<=4096&&Array.isArray(s.clauses)&&s.clauses.length<=50000&&s.clauses.every(c=>Array.isArray(c)&&c.length<=12&&c.every(l=>Number.isInteger(l)&&l&&Math.abs(l)<=s.n));
const iface=(s,V)=>Array.isArray(V)&&V.every((v,i)=>Number.isInteger(v)&&v>=1&&v<=s.n&&(!i||v>V[i-1]));
function meter(limit){ok(Number.isSafeInteger(limit)&&limit>=0&&limit<=20000000,"budget");return {work:0,tick(n=1){if(this.work+n>limit)throw Error("work");this.work+=n}}}
function initial(s,M){let N=[],ids=new Map();for(let i=0;i<s.clauses.length;i++){let c=canon(s.clauses[i]);M.tick(c.length+1);if(taut(c)||ids.has(key(c)))continue;ids.set(key(c),N.length);N.push({clause:c,source:i})}return N}
function project(N,active,V){let map=new Map(V.map((v,i)=>[v,i+1]));return {kind:"cnf",n:V.length,clauses:[...active].sort((a,b)=>a-b).map(i=>N[i].clause.map(l=>Math.sign(l)*map.get(Math.abs(l))))}}
// Sorted-clause subset index: a path to a terminal is an existing
// clause contained in the queried clause. Charge index operations separately.
function trie(M){let root={next:new Map(),end:0};return {
 add(c,d){let t=root,path=[];for(let l of c){M.tick();if(!t.next.has(l))t.next.set(l,{next:new Map(),end:0});path.push([t,l]);t=t.next.get(l)}t.end+=d;if(d<0)for(let [p,l] of path.reverse()){M.tick();let u=p.next.get(l);if(u.end||u.next.size)break;p.next.delete(l)}},
 has(c){function scan(t,j){M.tick();if(t.end>0)return true;if(t.next.size<c.length-j){for(let [l,u] of t.next){M.tick();let i=c.indexOf(l,j);if(i>=0&&scan(u,i+1))return true}}else for(let i=j;i<c.length;i++){M.tick();let u=t.next.get(c[i]);if(u&&scan(u,i+1))return true}return false}return scan(root,0)}
}}
function prepare(s,V,{work=5000000,verification=10000000,width=8,pairCap=100000,nodeCap=150000,retainFrontier=false,policy="pairs",lookahead=3,maxGrowth=1000000,probeCap=16}={}){
ok(valid(s)&&iface(s,V)&&Number.isInteger(width)&&width>=0&&width<=12&&Number.isSafeInteger(pairCap)&&pairCap>=0&&pairCap<=1000000&&Number.isInteger(nodeCap)&&nodeCap>=1&&nodeCap<=200000&&typeof retainFrontier==="boolean"&&["pairs","growth"].includes(policy)&&Number.isInteger(lookahead)&&lookahead>=1&&lookahead<=16&&Number.isInteger(maxGrowth)&&maxGrowth>=0&&maxGrowth<=1000000&&Number.isInteger(probeCap)&&probeCap>=1&&probeCap<=4096,"source");
let M=meter(work),source=bind(s),steps=[],refusals=[],peak=0,pairs=0,requested=V.slice(),retained=false;try{
let N=initial(s,M),base=N.length;if(base>nodeCap)throw Error("node-cap");let active=new Set(N.map((_,i)=>i)),byKey=new Map(N.map((q,i)=>[key(q.clause),i])),occ=new Map(),left=new Set(Array.from({length:s.n},(_,i)=>i+1).filter(v=>!V.includes(v)));
let T=policy==="growth"?trie(M):null,subsumed=0,probes=0,literals=0,peakLiterals=0;
function add(i){if(T){T.add(N[i].clause,1);literals+=N[i].clause.length}active.add(i);byKey.set(key(N[i].clause),i);for(let l of N[i].clause){M.tick();let S=occ.get(l)||new Set();S.add(i);occ.set(l,S)}}
function del(i){if(T){T.add(N[i].clause,-1);literals-=N[i].clause.length}active.delete(i);byKey.delete(key(N[i].clause));for(let l of N[i].clause){M.tick();occ.get(l).delete(i)}}
for(let i=0;i<base;i++)add(i);peak=active.size;peakLiterals=literals;
while(left.size){let cand=[];for(let v of left){M.tick();let p=occ.get(v)?.size||0,n=occ.get(-v)?.size||0;cand.push({v,cost:p*n,size:p+n})}cand.sort((a,b)=>a.cost-b.cost||a.size-b.size||a.v-b.v);let chosen=null,feasible=0,scanned=0;refusals=[];
for(let {v,cost} of cand){if(T&&scanned++>=probeCap){refusals.push({reason:"candidate-probe-cap",unexamined:cand.length-probeCap});break}if(cost>pairCap){refusals.push({v,reason:"pair-cap",cost});continue}let pos=[...(occ.get(v)||[])].sort((a,b)=>a-b),neg=[...(occ.get(-v)||[])].sort((a,b)=>a-b),R=new Map(),bad=false;
for(let a of pos){for(let b of neg){M.tick(N[a].clause.length+N[b].clause.length+1);pairs++;let c=canon([...N[a].clause.filter(l=>l!==v),...N[b].clause.filter(l=>l!==-v)]);if(taut(c))continue;if(!T&&c.length>width){bad=true;break}let k=key(c);if(!R.has(k)&&!byKey.has(k))R.set(k,{a,b,clause:c})}if(bad)break}
if(T){probes++;let L=trie(M),clean=new Map();for(let [k,q] of [...R].sort((a,b)=>a[1].clause.length-b[1].clause.length)){if(T.has(q.clause)||L.has(q.clause)){subsumed++;continue}if(q.clause.length>width){bad=true;break}L.add(q.clause,1);clean.set(k,q)}R=clean}
if(bad){refusals.push({v,reason:"width"});continue}if(N.length+R.size>nodeCap){refusals.push({v,reason:"node-cap"});continue}
if(!T){chosen={v,pos,neg,R};break}
let delta=[...R.values()].reduce((a,q)=>a+q.clause.length,0)-[...pos,...neg].reduce((a,i)=>a+N[i].clause.length,0);if(delta>maxGrowth){refusals.push({v,reason:"literal-growth",delta});continue}let score=delta+R.size-pos.length-neg.length;if(!chosen||score<chosen.score)chosen={v,pos,neg,R,score};if(++feasible>=lookahead)break}
if(!chosen){if(retainFrontier){V=[...V,...left].sort((a,b)=>a-b);retained=true;break}return {source,status:"UNKNOWN",reason:"projection-frontier",interface:V,steps,remaining:[...left],refusals,metrics:{work:M.work,pairs,peak,base,nodes:N.length}}}
let {v,pos,neg,R}=chosen;for(let i of [...pos,...neg])del(i);let added=[];for(let q of R.values()){let i=N.length;N.push(q);add(i);added.push(i)}steps.push({v,removed:[...pos,...neg],added});left.delete(v);peak=Math.max(peak,active.size);peakLiterals=Math.max(peakLiterals,literals)}
let r={source,status:"exact",interface:V,...(T?{policy:"growth"}:{}),...(retained?{requestedInterface:requested,frontierRefusals:refusals}:{}),nodes:N,steps,active:[...active].sort((a,b)=>a-b),projection:project(N,active,V),metrics:{work:M.work,pairs,peak,base,nodes:N.length,...(T?{subsumed,probes,literals,peakLiterals}:{})}};return verify(s,r,verification)?r:{source,status:"UNKNOWN",reason:"verification-refused",metrics:r.metrics}
}catch(e){if(["work","node-cap"].includes(e.message))return{source,status:"UNKNOWN",reason:e.message,steps,refusals,metrics:{work:M.work,pairs,peak}};throw e}}
function verify(s,r,limit=10000000,audit=null){let M;try{
M=meter(limit);if(!valid(s)||r?.source!==bind(s)||r.status!=="exact"||!iface(s,r.interface)||!Array.isArray(r.nodes)||r.nodes.length>200000||!Array.isArray(r.steps)||r.steps.length!==s.n-r.interface.length)return false;
let N=initial(s,M),base=N.length;if(r.requestedInterface!==undefined&&(!iface(s,r.requestedInterface)||!r.requestedInterface.every(v=>r.interface.includes(v))))return false;if(r.nodes.length<base||N.some((q,i)=>!same(q,r.nodes[i])))return false;let A=new Set(N.map((_,i)=>i)),done=new Set(r.interface),occ=new Map(),keys=new Map(),T=r.policy==="growth";if(r.policy!==undefined&&r.policy!=="growth")return false;
function add(i){A.add(i);keys.set(key(N[i].clause),i);for(let l of N[i].clause){M.tick();let t=occ.get(l)||new Set();t.add(i);occ.set(l,t)}}
function del(i){A.delete(i);keys.delete(key(N[i].clause));for(let l of N[i].clause){M.tick();occ.get(l).delete(i)}}
for(let i=0;i<base;i++)add(i);
for(let t of r.steps){let v=t.v;if(!Number.isInteger(v)||v<1||v>s.n||done.has(v)||!Array.isArray(t.removed)||!Array.isArray(t.added))return false;done.add(v);
let p=[...(occ.get(v)||[])],n=[...(occ.get(-v)||[])],removed=[...p,...n];if(!same([...removed].sort((a,b)=>a-b),[...t.removed].sort((a,b)=>a-b)))return false;
let expected=new Set();for(let a of p)for(let b of n){M.tick(N[a].clause.length+N[b].clause.length+1);let c=new Set();for(let l of N[a].clause)if(l!==v)c.add(l);for(let l of N[b].clause)if(l!==-v)c.add(l);if([...c].some(l=>c.has(-l)))continue;expected.add(key([...c].sort((a,b)=>a-b)))}
for(let i of removed)del(i);
for(let i of t.added){if(i!==N.length||i>=r.nodes.length)return false;let q=r.nodes[i];if(!q||!p.includes(q.a)||!n.includes(q.b)||!Array.isArray(q.clause)||q.clause.length>12)return false;let c=canon([...N[q.a].clause.filter(l=>l!==v),...N[q.b].clause.filter(l=>l!==-v)]);if(taut(c)||!same(c,q.clause)||keys.has(key(c))||!expected.has(key(c)))return false;N.push(q);add(i)}
for(let k of expected){M.tick();if(!keys.has(k)){if(!T)return false;let c=k===""?[]:k.split(",").map(Number),S=new Set(c),found=keys.has("");for(let l of c){if(found)break;for(let i of occ.get(l)||[]){M.tick(N[i].clause.length+1);if(N[i].clause.every(x=>S.has(x))){found=true;break}}}if(!found)return false}}}
return N.length===r.nodes.length&&same([...A].sort((a,b)=>a-b),r.active)&&same(project(N,A,r.interface),r.projection)
}catch{return false}finally{if(audit&&M)audit.work=M.work}}
function holds(c,a){return c.some(l=>a[Math.abs(l)-1]===Number(l>0))}
function evaluate(s,r,values,{work=3000000}={}){ok(Array.isArray(values)&&values.length===r?.interface?.length&&values.every(v=>v===0||v===1),"intention");let M=meter(work);try{
for(let i=0;i<r.projection.clauses.length;i++){let c=r.projection.clauses[i];M.tick(c.length+1);if(!holds(c,values))return {status:"impossible",clause:r.active[i],metrics:{work:M.work}}}
let a=Array(s.n).fill(null);r.interface.forEach((v,i)=>a[v-1]=values[i]);for(let t of [...r.steps].reverse()){let need=null;for(let i of t.removed){let c=r.nodes[i].clause;M.tick(c.length+1);if(c.some(l=>Math.abs(l)!==t.v&&a[Math.abs(l)-1]===Number(l>0)))continue;let b=Number(c.includes(t.v));if(need!==null&&need!==b)throw Error("reconstruction");need=b}a[t.v-1]=need??0}for(let c of s.clauses){M.tick(c.length+1);ok(holds(c,a),"witness")}return {status:"possible",witness:a,metrics:{work:M.work}}
}catch(e){if(e.message==="work")return {status:"UNKNOWN",reason:"work",metrics:{work:M.work}};throw e}}
function observe(s,r,values,{verification=10000000,work=3000000}={}){let audit={work:0};if(!verify(s,r,verification,audit))return {status:"UNKNOWN",reason:"ground-refused",verificationWork:audit.work};return {...evaluate(s,r,values,{work}),verificationWork:audit.work}}
function admit(s,r,verification=10000000){let S=JSON.parse(JSON.stringify(s)),R=JSON.parse(JSON.stringify(r)),audit={work:0};if(!verify(S,R,verification,audit))return {status:"UNKNOWN",reason:"ground-refused",verificationWork:audit.work};return {status:"admitted",verificationWork:audit.work,projection:()=>JSON.parse(JSON.stringify(R.projection)),observe:(values,options)=>evaluate(S,R,values,options)}}
return {prepare,verify,observe,admit}
}
module.exports=makeGround();
