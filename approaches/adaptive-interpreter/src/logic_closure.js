// SG-018: Boolean quotient algebra, degree-bounded consequence closure and proof DAGs.
function makeLogic(){
"use strict";
const ok=(b,m)=>{if(!b)throw Error(m)},same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
function valid(s){return s&&Number.isInteger(s.n)&&s.n>=1&&s.n<=512&&Array.isArray(s.clauses)&&s.clauses.length<=20000&&s.clauses.every(c=>Array.isArray(c)&&c.length<=12&&c.every(x=>Number.isInteger(x)&&x!==0&&Math.abs(x)<=s.n))}
const bind=s=>JSON.stringify({n:s.n,clauses:s.clauses});
function meter(limit){ok(Number.isSafeInteger(limit)&&limit>=0&&limit<=20000000,"budget");return {work:0,tick(n=1){if(this.work+n>limit)throw Error("work");this.work+=n}}}
const bit=i=>1n<<BigInt(i-1);
function degree(x){let n=0;while(x){x&=x-1n;n++}return n}
function toggle(S,x){if(S.has(x))S.delete(x);else S.add(x)}
function clause(c){let S=new Set([0n]);for(let x of new Set(c)){let t=bit(Math.abs(x)),T=new Set();for(let a of S){if(x>0)toggle(T,a);toggle(T,a|t)}S=T}return S}
function ordered(S){return [...S].sort((a,b)=>degree(a)-degree(b)||(a<b?-1:a>b?1:0))}
function lead(S){let b=null,d=-1;for(let x of S){let k=degree(x);if(k>d||k===d&&x>b){b=x;d=k}}return b}
function xor(A,B,M){let C=new Set(A);for(let b of B){M.tick();toggle(C,b)}return C}
function mult(A,x,M){let C=new Set();for(let a of A){M.tick();toggle(C,a|x)}return C}
function enc(A){return ordered(A).map(String)}
function solve(s,{degreeCap=3,work=2000000,rowCap=20000,nodeCap=100000,localFirst=true}={}){
ok(valid(s)&&Number.isInteger(degreeCap)&&degreeCap>=0&&degreeCap<=8&&Number.isInteger(rowCap)&&rowCap>=1&&rowCap<=100000&&Number.isInteger(nodeCap)&&nodeCap>=1&&nodeCap<=200000,"source");let M=meter(work),source=bind(s),basis=new Map(),nodes=[],queue=[],derived=0,initial=0,processed=0,phase="clauses",root=null,attempted=0;
function node(op,A){if(nodes.length>=nodeCap)throw Error("node-cap");nodes.push({...op,terms:enc(A)});return nodes.length-1}
function insert(A,id){while(A.size){let p=lead(A),b=basis.get(p);if(!b){if(basis.size>=rowCap)throw Error("row-cap");basis.set(p,{A,id});if(p===0n){root=id;return}if(degree(p)<degreeCap)queue.push(id);return}A=xor(A,b.A,M);id=node({op:"xor",a:id,b:b.id},A)}}
function result(){// Prune proof DAG to precisely the ancestors of the contradiction.
let used=new Set(),stack=[root];while(stack.length){let i=stack.pop();if(used.has(i))continue;used.add(i);let p=nodes[i];if(p.op==="xor")stack.push(p.a,p.b);if(p.op==="multiply")stack.push(p.a)}
let ids=[...used].sort((a,b)=>a-b),map=new Map(ids.map((x,i)=>[x,i])),proof=ids.map(i=>{let p={...nodes[i]};if(p.op==="xor"){p.a=map.get(p.a);p.b=map.get(p.b)}if(p.op==="multiply")p.a=map.get(p.a);return p});
return {source,status:"proved-unsat",degreeCap,proof,metrics:{work:M.work,rank:basis.size,initial,derived,processed,attempted,proofNodes:proof.length,phase}}}
try{for(let i=0;i<s.clauses.length;i++){let A=clause(s.clauses[i]);M.tick(A.size+1);if(!A.size||degree(lead(A))>degreeCap)continue;initial++;insert(A,node({op:"clause",i},A));if(root!==null)return result()}
phase="closure";let local=0,global=0;function variables(A){let support=0n;for(let a of A)support|=a;let vars=[];for(let x=1;x<=s.n;x++)if(support&bit(x))vars.push(x);return vars}
function extend(id,xs){let A=new Set(nodes[id].terms.map(BigInt));processed++;for(let x of xs){M.tick();attempted++;let C=mult(A,bit(x),M);if(!C.size)continue;derived++;insert(C,node({op:"multiply",a:id,x},C));if(root!==null)return true}return false}
while(global<queue.length){if(localFirst&&local<queue.length){let id=queue[local++],A=new Set(nodes[id].terms.map(BigInt));if(extend(id,variables(A)))return result();continue}let id=queue[global++],A=new Set(nodes[id].terms.map(BigInt)),localVars=new Set(localFirst?variables(A):[]);if(extend(id,Array.from({length:s.n},(_,i)=>i+1).filter(x=>!localVars.has(x))))return result()}
return {source,status:"UNKNOWN",reason:"saturated-truncated-closure",degreeCap,metrics:{work:M.work,rank:basis.size,initial,derived,processed,attempted},basis:[...basis.values()].map(b=>enc(b.A))}
}catch(e){if(["work","row-cap","node-cap"].includes(e.message))return {source,status:"UNKNOWN",reason:e.message,degreeCap,metrics:{work:M.work,rank:basis.size,initial,derived,processed,attempted,phase}};throw e}}
function verify(s,r,limit=10000000){try{if(!valid(s)||r?.source!==bind(s)||r.status!=="proved-unsat"||!Number.isInteger(r.degreeCap)||r.degreeCap<0||r.degreeCap>8||!Array.isArray(r.proof)||!r.proof.length||r.proof.length>200000)return false;let M=meter(limit),P=[],cap=r.degreeCap;
for(let i=0;i<r.proof.length;i++){let p=r.proof[i],A;if(!p||!Array.isArray(p.terms))return false;const prev=x=>Number.isInteger(x)&&x>=0&&x<i;
if(p.op==="clause"){if(!Number.isInteger(p.i)||p.i<0||p.i>=s.clauses.length)return false;
 // Independent expansion: a false clause fixes its positive variables to 0
 // and negative variables to 1. Expand only the positive literals.
let c=s.clauses[p.i],positive=[...new Set(c.filter(x=>x>0))],negative=[...new Set(c.filter(x=>x<0).map(x=>-x))];A=new Set();if(!positive.some(x=>negative.includes(x))){let base=negative.reduce((a,x)=>a|bit(x),0n);for(let j=0;j<2**positive.length;j++){M.tick();let a=base;for(let k=0;k<positive.length;k++)if(j&(1<<k))a|=bit(positive[k]);A.add(a)}}}
else if(p.op==="xor"){if(!prev(p.a)||!prev(p.b))return false;A=new Set();for(let a of [...P[p.a],...P[p.b]]){M.tick();toggle(A,a)}}
else if(p.op==="multiply"){if(!prev(p.a)||!Number.isInteger(p.x)||p.x<1||p.x>s.n||[...P[p.a]].some(a=>degree(a)>=cap))return false;A=new Set();for(let a of P[p.a]){M.tick();toggle(A,a|bit(p.x))}}
else return false;if([...A].some(a=>degree(a)>cap)||!same(enc(A),p.terms))return false;P.push(A)}
return P.at(-1).size===1&&P.at(-1).has(0n)
}catch{return false}}
function verifyWitness(s,w){return valid(s)&&Array.isArray(w)&&w.length===s.n&&w.every(x=>x===0||x===1)&&s.clauses.every(c=>c.some(x=>w[Math.abs(x)-1]===Number(x>0)))}
function verifyObstruction(s,r,limit=10000000){try{if(!valid(s)||r?.source!==bind(s)||r.status!=="UNKNOWN"||r.reason!=="saturated-truncated-closure"||!Number.isInteger(r.degreeCap)||r.degreeCap<0||r.degreeCap>8||!Array.isArray(r.basis)||r.basis.length>100000)return false;let M=meter(limit),B=new Map(),cap=r.degreeCap;
 for(let row of r.basis){if(!Array.isArray(row)||!row.length||!row.every(x=>typeof x==="string"&&/^(0|[1-9][0-9]*)$/.test(x)))return false;let A=new Set(row.map(BigInt));if(A.size!==row.length||[...A].some(x=>x>=1n<<BigInt(s.n)||degree(x)>cap))return false;let p=lead(A);if(B.has(p)||p===0n)return false;B.set(p,A)}
 function contains(A){while(A.size){let p=lead(A),b=B.get(p);if(!b)return false;A=xor(A,b,M)}return true}
 for(let c of s.clauses){let A=clause(c);M.tick(A.size+1);if(A.size&&degree(lead(A))<=cap&&!contains(A))return false}
 for(let [p,A] of B)if(degree(p)<cap)for(let x=1;x<=s.n;x++){M.tick();if(!contains(mult(A,bit(x),M)))return false}
 return true
}catch{return false}}
return {solve,verify,verifyWitness,verifyObstruction}
}
module.exports=makeLogic();
