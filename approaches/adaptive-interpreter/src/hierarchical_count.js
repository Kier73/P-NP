// SG-023: source-qualified hierarchical weighted elimination and reusable conditional counts.
function makeHierarchy(){
"use strict";
const ok=(b,m)=>{if(!b)throw Error(m)},same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),sort=a=>[...new Set(a)].sort((x,y)=>x-y),bind=s=>JSON.stringify({kind:s.kind,n:s.n,clauses:s.clauses});
const valid=s=>s?.kind==="cnf"&&Number.isInteger(s.n)&&s.n>=1&&s.n<=4096&&Array.isArray(s.clauses)&&s.clauses.length<=50000&&s.clauses.every(c=>Array.isArray(c)&&c.length<=12&&c.every(l=>Number.isInteger(l)&&l&&Math.abs(l)<=s.n));
function meter(limit){ok(Number.isSafeInteger(limit)&&limit>=0&&limit<=20000000,"budget");return{work:0,tick(n=1){if(this.work+n>limit)throw Error("work");this.work+=n}}}
function plan(s,{work=5000000,width=12}={}){ok(valid(s)&&Number.isInteger(width)&&width>=1&&width<=16,"source");let M=meter(work),nodes=[],active=new Set(),inc=Array.from({length:s.n+1},()=>new Set()),left=new Set(Array.from({length:s.n},(_,i)=>i+1)),order=[],peak=0,heap=[],version=Array(s.n+1).fill(0);
function add(q){let i=nodes.length;nodes.push(q);active.add(i);for(let v of q.scope){M.tick();inc[v].add(i)}return i}
function del(i){active.delete(i);for(let v of nodes[i].scope){M.tick();inc[v].delete(i)}}
function less(a,b){return a.size<b.size||a.size===b.size&&(a.degree<b.degree||a.degree===b.degree&&a.v<b.v)}
function push(q){let i=heap.length;heap.push(q);while(i){M.tick();let j=(i-1)>>1;if(!less(q,heap[j]))break;heap[i]=heap[j];i=j}heap[i]=q}
function pop(){let q=heap[0],x=heap.pop();if(heap.length){let i=0;while(2*i+1<heap.length){M.tick();let j=2*i+1;if(j+1<heap.length&&less(heap[j+1],heap[j]))j++;if(!less(heap[j],x))break;heap[i]=heap[j];i=j}heap[i]=x}return q}
function score(v){let inputs=[...inc[v]],joint=new Set([v]);M.tick(inputs.length+1);for(let i of inputs)for(let w of nodes[i].scope){M.tick();joint.add(w)}let scope=sort([...joint]);push({v,inputs,joint:scope,size:scope.length,degree:inputs.length,version:++version[v]})}
try{for(let i=0;i<s.clauses.length;i++){let scope=sort(s.clauses[i].map(Math.abs));M.tick(s.clauses[i].length+1);if(scope.length>width)throw Error("width");add({kind:"clause",index:i,scope});peak=Math.max(peak,scope.length)}
for(let v of left)add({kind:"evidence",v,scope:[v]});for(let v of left)score(v);
while(left.size){let q;do{M.tick();q=pop()}while(!left.has(q.v)||q.version!==version[q.v]);let {v,inputs,joint}=q;if(joint.length>width)return {status:"UNKNOWN",reason:"width",work:M.work,completed:order.length,nextWidth:joint.length,peak};peak=Math.max(peak,joint.length);let scope=joint.filter(w=>w!==v);for(let i of inputs)del(i);add({kind:"sum",v,inputs:inputs.sort((a,b)=>a-b),joint,scope});left.delete(v);order.push(v);for(let w of scope)score(w)}
nodes.push({kind:"product",inputs:[...active].sort((a,b)=>a-b),scope:[]});return {status:"planned",source:bind(s),width,nodes,order,metrics:{work:M.work,peak,nodes:nodes.length}}
}catch(e){if(["work","width"].includes(e.message))return{status:"UNKNOWN",reason:e.message,work:M.work,completed:order.length,peak};throw e}}
function checkPlan(s,p,M){if(!valid(s)||p?.status!=="planned"||p.source!==bind(s)||!Number.isInteger(p.width)||p.width<1||p.width>16||!Array.isArray(p.nodes)||p.nodes.length!==s.clauses.length+2*s.n+1||!Array.isArray(p.order)||p.order.length!==s.n)return false;let active=new Map(),inc=Array.from({length:s.n+1},()=>new Set()),seen=new Set();
function add(i,scope){active.set(i,scope);for(let v of scope){M.tick();inc[v].add(i)}}
function del(i){for(let v of active.get(i)){M.tick();inc[v].delete(i)}active.delete(i)}
for(let i=0;i<s.clauses.length+s.n;i++){M.tick();let q=p.nodes[i],e=i<s.clauses.length?{kind:"clause",index:i,scope:sort(s.clauses[i].map(Math.abs))}:{kind:"evidence",v:i-s.clauses.length+1,scope:[i-s.clauses.length+1]};if(!same(q,e)||e.scope.length>p.width)return false;add(i,e.scope)}
for(let j=0;j<s.n;j++){M.tick();let i=s.clauses.length+s.n+j,q=p.nodes[i],v=p.order[j];if(!Number.isInteger(v)||v<1||v>s.n||seen.has(v))return false;seen.add(v);let inputs=sort([...inc[v]]),joint=sort([v,...inputs.flatMap(k=>active.get(k))]),scope=joint.filter(w=>w!==v);M.tick(inputs.length+joint.length);if(joint.length>p.width||!same(q,{kind:"sum",v,inputs,joint,scope}))return false;for(let k of inputs)del(k);add(i,scope)}
return [...active.values()].every(a=>!a.length)&&same(p.nodes.at(-1),{kind:"product",inputs:sort([...active.keys()]),scope:[]})}
function verifyPlan(s,p,limit=10000000){try{return checkPlan(s,p,meter(limit))}catch{return false}}
function evidence(s,L){ok(Array.isArray(L)&&L.length<=2*s.n&&L.every(l=>Number.isInteger(l)&&l&&Math.abs(l)<=s.n),"intention");let a=Array(s.n+1).fill(3);for(let l of L)a[Math.abs(l)]&=l>0?2:1;return a}
function lookup(mask,positions){let j=0;for(let i=0;i<positions.length;i++)j|=(mask>>positions[i]&1)<<i;return j}
function compute(s,p,i,A,T,M){let q=p.nodes[i];if(q.kind==="clause"){let c=s.clauses[q.index],a=c.map(l=>[q.scope.indexOf(Math.abs(l)),Number(l>0)]);return Array.from({length:2**q.scope.length},(_,x)=>{M.tick(c.length+1);return a.some(([j,b])=>(x>>j&1)===b)?1n:0n})}
if(q.kind==="evidence"){M.tick(2);return [BigInt(A[q.v]&1),BigInt(A[q.v]>>1&1)]}
if(q.kind==="product"){let z=1n;for(let j of q.inputs){M.tick();z*=T[j][0]}return [z]}
let pos=q.inputs.map(j=>p.nodes[j].scope.map(v=>q.joint.indexOf(v))),v=q.joint.indexOf(q.v),R=Array(2**q.scope.length).fill(0n);for(let x=0;x<2**q.joint.length;x++){let z=1n;M.tick();for(let k=0;k<q.inputs.length;k++){M.tick(pos[k].length+1);z*=T[q.inputs[k]][lookup(x,pos[k])]}let y=(x&((1<<v)-1))|((x>>(v+1))<<v);R[y]+=z}return R}
// Each factor occurrence has exactly one consumer. For a fixed boundary,
// a sum node is a disjoint union over its eliminated bit, and a product
// node is a Cartesian product of independently eliminated assignments.
function navigate(s,p,T,rank,M){let a=Array(s.n+1).fill(-1),todo=[[p.nodes.length-1,rank]];
 function cell(j){let n=p.nodes[j],x=0;for(let i=0;i<n.scope.length;i++){M.tick();ok(a[n.scope[i]]>=0,"unbound separator");x|=a[n.scope[i]]<<i}return T[j][x]}
 while(todo.length){let [i,k]=todo.pop(),q=p.nodes[i];M.tick();if(q.kind==="clause"||q.kind==="evidence"){ok(k===0n&&cell(i)===1n,"leaf rank");continue}
 if(q.kind==="sum"){a[q.v]=0;let z=1n;for(let j of q.inputs){M.tick();z*=cell(j)}if(k>=z){k-=z;a[q.v]=1}}
 for(let j of q.inputs){M.tick();let w=cell(j);ok(w>0n,"rank branch");todo.push([j,k%w]);k/=w}ok(k===0n,"rank overflow")}
 let w=a.slice(1);for(let c of s.clauses){M.tick(c.length+1);ok(c.some(l=>w[Math.abs(l)-1]===Number(l>0)),"witness")}return w}
function inverse(s,p,T,w,M){let a=[-1,...w],R=[];function cell(j,override=0){let q=p.nodes[j],x=0;for(let i=q.scope.length-1;i>=0;i--){M.tick();let v=q.scope[i];x=2*x+(v===override?0:a[v])}return T[j][x]}
 for(let q of p.nodes){M.tick();if(q.kind==="clause"||q.kind==="evidence"){R.push(0n);continue}let rank=0n,m=1n;for(let j of q.inputs){M.tick();let c=cell(j);ok(c>0n&&R[j]<c,"witness branch");rank+=R[j]*m;m*=c}if(q.kind==="sum"&&a[q.v]===1){let offset=1n;for(let j of q.inputs){M.tick();offset*=cell(j,q.v)}rank+=offset}R.push(rank)}return R.at(-1)}
function admit(s,p,limit=10000000){let S=JSON.parse(JSON.stringify(s)),P=JSON.parse(JSON.stringify(p)),M=meter(limit);try{if(!checkPlan(S,P,M))return {status:"UNKNOWN",reason:"plan-refused",verificationWork:M.work}}catch{return {status:"UNKNOWN",reason:"plan-refused",verificationWork:M.work}}
let parents=Array(P.nodes.length).fill(-1);P.nodes.forEach((q,i)=>{for(let j of q.inputs||[])parents[j]=i});let T=null,last=null;
function query(L=[],{work=5000000}={}){let A=evidence(S,L),W=meter(work),dirty=new Set(),next=T?T.slice():Array(P.nodes.length);if(!T)P.nodes.forEach((_,i)=>dirty.add(i));else for(let v=1;v<=S.n;v++){if(A[v]!==last[v]){let j=S.clauses.length+v-1;while(j>=0&&!dirty.has(j)){dirty.add(j);j=parents[j]}}}
try{let ids=[...dirty].sort((a,b)=>a-b);W.tick(S.n+ids.length);for(let i of ids)next[i]=compute(S,P,i,A,next,W);let count=String(next.at(-1)[0]);T=next;last=A;return {status:"exact",assumptions:L.slice(),count,metrics:{work:W.work,recomputed:ids.length,reused:P.nodes.length-ids.length}}}catch(e){if(e.message==="work")return {status:"UNKNOWN",reason:"work",metrics:{work:W.work}};throw e}}
function unrank(rank,{work=5000000}={}){ok(T&&typeof rank==="string"&&/^(0|[1-9][0-9]*)$/.test(rank)&&rank.length<=1234,"rank");let k=BigInt(rank),W=meter(work);if(k>=T.at(-1)[0])return {status:"UNKNOWN",reason:"rank-outside",work:0};try{let w=navigate(S,P,T,k,W);ok(w.every((x,i)=>last[i+1]&(1<<x)),"intention witness");return {status:"exact",rank,witness:w,work:W.work}}catch(e){if(e.message==="work")return {status:"UNKNOWN",reason:"work",work:W.work};throw e}}
function rank(w,{work=5000000}={}){ok(T&&Array.isArray(w)&&w.length===S.n&&w.every((x,i)=>(x===0||x===1)&&(last[i+1]&(1<<x))),"witness");let W=meter(work);try{for(let c of S.clauses){W.tick(c.length+1);if(!c.some(l=>w[Math.abs(l)-1]===Number(l>0)))return {status:"UNKNOWN",reason:"not-model",work:W.work}}return {status:"exact",rank:String(inverse(S,P,T,w,W)),work:W.work}}catch(e){if(e.message==="work")return {status:"UNKNOWN",reason:"work",work:W.work};throw e}}
return {status:"admitted",verificationWork:M.work,query,unrank,rank}}
function verify(s,p,r,limit=10000000,audit=null,witness=null){let M;try{M=meter(limit);if(!checkPlan(s,p,M)||r?.status!=="exact"||typeof r.count!=="string"||!/^(0|[1-9][0-9]*)$/.test(r.count))return false;let A=evidence(s,r.assumptions),T=[],a=Array(s.n+1).fill(0);
function index(scope){let x=0;for(let j=scope.length-1;j>=0;j--){M.tick();x=2*x+a[scope[j]]}return x}
for(let q of p.nodes){if(q.kind==="clause"){let b=[];for(let x=0;x<2**q.scope.length;x++){q.scope.forEach((v,j)=>a[v]=x>>j&1);M.tick(s.clauses[q.index].length+1);b.push(s.clauses[q.index].some(l=>a[Math.abs(l)]===Number(l>0))?1n:0n)}T.push(b)}
else if(q.kind==="evidence"){M.tick(2);T.push([A[q.v]&1?1n:0n,A[q.v]&2?1n:0n])}
else if(q.kind==="sum"){let b=[];for(let x=0;x<2**q.scope.length;x++){q.scope.forEach((v,j)=>a[v]=x>>j&1);let z=0n;for(let v=0;v<2;v++){a[q.v]=v;let w=1n;M.tick();for(let j of q.inputs){M.tick();w*=T[j][index(p.nodes[j].scope)]}z+=w}b.push(z)}T.push(b)}
else{let z=1n;for(let j of q.inputs){M.tick();z*=T[j][0]}T.push([z])}}
if(r.count!==String(T.at(-1)[0]))return false;if(witness!==null){let w=witness.witness;if(witness.status!=="exact"||typeof witness.rank!=="string"||!/^(0|[1-9][0-9]*)$/.test(witness.rank)||witness.rank.length>1234||!Array.isArray(w)||w.length!==s.n||!w.every((x,i)=>(x===0||x===1)&&(A[i+1]&(1<<x))))return false;for(let c of s.clauses){M.tick(c.length+1);if(!c.some(l=>w[Math.abs(l)-1]===Number(l>0)))return false}let k=BigInt(witness.rank);if(k>=T.at(-1)[0]||inverse(s,p,T,w,M)!==k)return false}return true}catch{return false}finally{if(audit&&M)audit.work=M.work}}
return {plan,verifyPlan,admit,verify,verifyRank:(s,p,r,w,limit=10000000)=>verify(s,p,r,limit,null,w)}
}
module.exports=makeHierarchy();
