// SG-025: exact conditioned counting with memoized residual components and optional admitted RUP refinement.
function makeDense(G,C){
"use strict";
const ok=(b,m)=>{if(!b)throw Error(m)},same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),sort=a=>[...new Set(a)].sort((x,y)=>x-y),canon=c=>sort(c),bind=s=>JSON.stringify({kind:s.kind,n:s.n,clauses:s.clauses});
const valid=s=>s?.kind==="cnf"&&Number.isInteger(s.n)&&s.n>=1&&s.n<=4096&&Array.isArray(s.clauses)&&s.clauses.length<=50000&&s.clauses.every(c=>Array.isArray(c)&&c.length<=12&&c.every(l=>Number.isInteger(l)&&l&&Math.abs(l)<=s.n));
function meter(limit){ok(Number.isSafeInteger(limit)&&limit>=0&&limit<=20000000,"budget");return {work:0,tick(n=1){if(this.work+n>limit)throw Error("work");this.work+=n}}}
function normalize(C,M){let A=new Map();for(let q of C){M.tick(q.length+1);let c=canon(q);if(c.some(l=>c.includes(-l)))continue;A.set(c.join(","),c)}return [...A.values()].sort((a,b)=>a.length-b.length||(a.join(",")<b.join(",")?-1:a.join(",")>b.join(",")?1:0))}
function restrict(C,l,M){let D=[];for(let c of C){M.tick(c.length+1);if(!c.includes(l))D.push(c.filter(x=>x!==-l))}return normalize(D,M)}
function components(C,M){let inc=new Map();for(let i=0;i<C.length;i++)for(let l of C[i]){M.tick();let v=Math.abs(l),a=inc.get(v)||[];a.push(i);inc.set(v,a)}let used=new Set(),seen=new Set(),P=[];for(let i=0;i<C.length;i++){if(used.has(i))continue;let Q=[i];used.add(i);let V=[];for(let j=0;j<Q.length;j++)for(let l of C[Q[j]]){M.tick();let v=Math.abs(l);if(seen.has(v))continue;seen.add(v);V.push(v);for(let k of inc.get(v)){M.tick();if(!used.has(k)){used.add(k);Q.push(k)}}}P.push({V:sort(V),C:Q.sort((a,b)=>a-b).map(i=>C[i])})}return P}
function solve(s,{ledger=null,work=5000000,verification=10000000,nodeCap=100000}={}){
ok(valid(s)&&Number.isInteger(nodeCap)&&nodeCap>=1&&nodeCap<=100000,"source");let M=meter(work),nodes=[],memo=new Map(),hits=0,branches=0,splits=0,units=0,source=bind(s);
try{if(ledger&&!G.verifyLedger(s,ledger,verification))return {status:"UNKNOWN",reason:"ledger-refused"};let rows=ledger?.clauses||[],rootC=normalize([...s.clauses,...rows],M);
function visit(V,C){M.tick(V.length+1);if(nodes.length>=nodeCap)throw Error("node-cap");let key=JSON.stringify([V,C]),old=memo.get(key);if(old!==undefined){hits++;return old}
let node,count;let active=new Set(C.flatMap(c=>c.map(Math.abs))),free=V.filter(v=>!active.has(v));if(C[0]?.length===0){node={op:"zero"};count=0n}else if(!C.length){node={op:"free"};count=1n<<BigInt(V.length)}else if(free.length){let a=visit(V.filter(v=>active.has(v)),C);node={op:"factor",a,free:free.length};count=BigInt(nodes[a].count)<<BigInt(free.length)}
else if(C[0].length===1){let l=C[0][0],a=visit(V.filter(v=>v!==Math.abs(l)),restrict(C,l,M));node={op:"unit",l,a};count=BigInt(nodes[a].count);units++}
else{let P=components(C,M);if(P.length>1){let children=P.map(p=>visit(p.V,p.C));node={op:"product",children};count=children.reduce((a,b)=>a*BigInt(nodes[b].count),1n);splits++}else{let score=new Map();for(let c of C)for(let l of c){M.tick();let v=Math.abs(l);score.set(v,(score.get(v)||0)+(c.length===2?4:1))}let v=V.reduce((a,b)=>(score.get(b)||0)>(score.get(a)||0)?b:a),W=V.filter(x=>x!==v),a=visit(W,restrict(C,-v,M)),b=visit(W,restrict(C,v,M));node={op:"branch",v,a,b};count=BigInt(nodes[a].count)+BigInt(nodes[b].count);branches++}}
if(nodes.length>=nodeCap)throw Error("node-cap");let i=nodes.length;nodes.push({...node,count:String(count)});memo.set(key,i);return i}
let root=visit(Array.from({length:s.n},(_,i)=>i+1),rootC),r={status:"exact",source,ledger,nodes,root,count:nodes[root].count,metrics:{work:M.work,nodes:nodes.length,hits,branches,splits,units}};let audit={work:0};if(!verify(s,r,verification,audit))return {status:"UNKNOWN",reason:"verification-refused",metrics:r.metrics,verificationWork:audit.work};r.verificationWork=audit.work;return r
}catch(e){if(["work","node-cap"].includes(e.message)||e instanceof RangeError)return {status:"UNKNOWN",reason:e instanceof RangeError?"stack":e.message,metrics:{work:M.work,nodes:nodes.length,hits,branches,splits,units}};throw e}}
function verify(s,r,limit=10000000,audit=null){let M;try{M=meter(limit);if(!valid(s)||r?.source!==bind(s)||r.status!=="exact"||!Array.isArray(r.nodes)||r.nodes.length>100000||r.root!==r.nodes.length-1)return false;if(r.ledger){let a={work:0};if(!G.verifyLedger(s,r.ledger,limit,a))return false;M.tick(a.work)}
let contexts=new Map(),C0=normalize([...s.clauses,...(r.ledger?.clauses||[])],M);
function check(i,V,C,parent){M.tick(V.length+1);if(!Number.isInteger(i)||i<0||i>=parent)return null;let key=JSON.stringify([V,C]);if(contexts.has(i))return contexts.get(i)===key?BigInt(r.nodes[i].count):null;let q=r.nodes[i];if(!q||typeof q.count!=="string"||!/^(0|[1-9][0-9]*)$/.test(q.count)||q.count.length>1234)return null;let z=null,A=new Set(C.flatMap(c=>c.map(Math.abs)));
function sub(j,l){let D=[];for(let c of C){M.tick(c.length+1);let sat=false,d=[];for(let x of c){if(x===l)sat=true;else if(x!==-l)d.push(x)}if(!sat)D.push(d)}return check(j,V.filter(v=>v!==Math.abs(l)),normalize(D,M),i)}
if(q.op==="zero"&&C.some(c=>!c.length))z=0n;
else if(q.op==="free"&&!C.length)z=1n<<BigInt(V.length);
else if(q.op==="factor"){let W=V.filter(v=>A.has(v)),k=V.length-W.length;if(k>0&&q.free===k){let a=check(q.a,W,C,i);if(a!==null)z=a<<BigInt(k)}}
else if(q.op==="unit"&&C.some(c=>c.length===1&&c[0]===q.l)&&V.includes(Math.abs(q.l)))z=sub(q.a,q.l);
else if(q.op==="branch"&&V.includes(q.v)){let a=sub(q.a,-q.v),b=sub(q.b,q.v);if(a!==null&&b!==null)z=a+b}
else if(q.op==="product"&&Array.isArray(q.children)){// Independent component discovery via repeated clause expansion.
let rest=new Set(C.map((_,j)=>j)),P=[];while(rest.size){let Q=[rest.values().next().value],W=new Set();rest.delete(Q[0]);for(let at=0;at<Q.length;at++){let c=C[Q[at]];for(let l of c)W.add(Math.abs(l));for(let j of rest){M.tick(C[j].length+1);if(C[j].some(l=>W.has(Math.abs(l)))){rest.delete(j);Q.push(j)}}}P.push({V:sort([...W]),C:Q.sort((a,b)=>a-b).map(j=>C[j])})}
if(P.length>1&&q.children.length===P.length&&P.reduce((a,p)=>a+p.V.length,0)===V.length){z=1n;for(let j=0;j<P.length;j++){let a=check(q.children[j],P[j].V,P[j].C,i);if(a===null)return null;z*=a}}}
if(z===null||String(z)!==q.count)return null;contexts.set(i,key);return z}
let z=check(r.root,Array.from({length:s.n},(_,i)=>i+1),C0,r.nodes.length);return z!==null&&String(z)===r.count&&contexts.size===r.nodes.length
}catch{return false}finally{if(audit&&M)audit.work=M.work}}
return {solve,verify}
}
module.exports=makeDense(require('./ground_memory.js'),require('./conflict_ground.js'));
