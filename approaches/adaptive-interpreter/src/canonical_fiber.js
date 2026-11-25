// SG-032: canonical residual-function quotient and exact bucket abstraction.
function makeQuotient(){
"use strict";
const valid=s=>s?.kind==="cnf"&&Number.isInteger(s.n)&&s.n>=1&&s.n<=4096&&Array.isArray(s.clauses)&&s.clauses.length<=50000&&s.clauses.every(c=>Array.isArray(c)&&c.length<=3&&c.every(l=>Number.isInteger(l)&&l!==0&&Math.abs(l)<=s.n));
const bind=s=>JSON.stringify(s),same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),bit=v=>1n<<BigInt(v-1);
const length=s=>1+s.n+s.clauses.reduce((a,c)=>a+c.length+1,0),contract=s=>Math.min(20000000,16*length(s)**2);
const holds=(s,w)=>Array.isArray(w)&&w.length===s.n&&w.every(b=>b===0||b===1)&&s.clauses.every(c=>c.some(l=>w[Math.abs(l)-1]===Number(l>0)));
function meter(cap){return {work:0,tick(n=1){if(this.work+n>cap)throw Error("work");this.work+=n}}}
const vars=s=>[...new Set(s.clauses.flat().map(Math.abs))].sort((a,b)=>a-b);
function arrange(B,S,M,policy){
 if(policy==="id")return B.sort((a,b)=>{M.tick();return a-b});
 const W=new Map();for(const i of B){let x=S[i],n=0;while(x){M.tick();x&=x-1n;n++;}W.set(i,n);}
 return B.sort((a,b)=>{M.tick();return W.get(a)-W.get(b)||a-b});
}
function ordering(s,policy,M){
 const V=vars(s),count=new Map(V.map(v=>[v,0]));M.tick(s.n+1);
 for(const c of s.clauses){M.tick(c.length+1);for(const l of c)count.set(Math.abs(l),count.get(Math.abs(l))+1);}
 if(policy==="forward")return V;
 if(policy==="occurrence")return V.sort((a,b)=>{M.tick();return count.get(a)-count.get(b)||a-b});
 const A=new Map(V.map(v=>[v,new Set()]));for(const c of s.clauses){const W=[...new Set(c.map(Math.abs))];for(let i=0;i<W.length;i++)for(let j=i+1;j<W.length;j++){M.tick();A.get(W[i]).add(W[j]);A.get(W[j]).add(W[i]);}}
 const order=[];while(A.size){let v=null,k=Infinity;for(const [u,N] of A){M.tick();let price=N.size;if(policy==="min-fill"){const V=[...N];let fill=0;for(let i=0;i<V.length;i++)for(let j=i+1;j<V.length;j++){M.tick();if(!A.get(V[i]).has(V[j]))fill++;}price=fill*(s.n+1)+N.size;}if(price<k){v=u;k=price;}}const N=[...A.get(v)];A.delete(v);for(let i=0;i<N.length;i++){A.get(N[i]).delete(v);M.tick();for(let j=i+1;j<N.length;j++){M.tick();A.get(N[i]).add(N[j]);A.get(N[j]).add(N[i]);}}order.push(v);}
 return order;
}
// Reduced ordered decision diagrams are canonical for one variable order.
// Nodes have two distinct children, each strictly later in that order.
function run(s,{policy="min-degree",work=contract(s),joinFirst=false,joinPolicy="id",admission="structural"}={}){
 if(!valid(s)||typeof joinFirst!=="boolean"||!["structural","decision"].includes(admission)||!["id","support"].includes(joinPolicy)||!["forward","occurrence","min-degree","min-fill"].includes(policy)||!Number.isSafeInteger(work)||work<0||work>contract(s))throw Error("contract");
 const M=meter(work),N=[null,null],S=[0n,0n],K=new Map(),cache=new Map(),stages=[];let order=[],initial=[],active=new Set(),peak=0,mergeCalls=0,hits=0,allocated=0,peakFactorCount=0,stageStats=[],wholeRoot=null;
 const metrics=()=>({work:M.work,nodes:N.length,stages:stages.length,peakFactorCount,peakJoinedNodes:peak,mergeCalls,hits,allocated,wholeRoot,contract:contract(s),lastCompleted:stageStats.at(-1)??null});
 try{
  order=ordering(s,policy,M);const rank=new Map(order.map((v,i)=>[v,i]));
  function mk(v,lo,hi){M.tick();if(lo===hi)return lo;const k=v+":"+lo+":"+hi;if(K.has(k))return K.get(k);const i=N.length;N.push({v,lo,hi});S.push(bit(v)|S[lo]|S[hi]);K.set(k,i);allocated++;return i;}
  function lit(l){return l>0?mk(l,0,1):mk(-l,1,0);}
  function apply(op,a,b){
   M.tick();mergeCalls++;if(a===b)return a;
   if(op==="and"){if(a===0||b===0)return 0;if(a===1)return b;if(b===1)return a;}
   else{if(a===1||b===1)return 1;if(a===0)return b;if(b===0)return a;}
   if(a>b)[a,b]=[b,a];const k=op+":"+a+":"+b;if(cache.has(k)){hits++;return cache.get(k);}
   const A=N[a],B=N[b],v=rank.get(A.v)<=rank.get(B.v)?A.v:B.v;
   const lo=apply(op,A.v===v?A.lo:a,B.v===v?B.lo:b),hi=apply(op,A.v===v?A.hi:a,B.v===v?B.hi:b),r=mk(v,lo,hi);cache.set(k,r);return r;
  }
  function absorb(z){M.tick();if(z===0){active.clear();active.add(0);}else if(z!==1&&!active.has(0))active.add(z);peakFactorCount=Math.max(peakFactorCount,active.size);}
  // Source factors are built in the input clause order; duplicates vanish.
  for(const c of s.clauses){M.tick(c.length+1);let r=0;for(const l of c)r=apply("or",r,lit(l));initial.push(r);absorb(r);}
  function size(r){let A=[r],V=new Set();while(A.length){let i=A.pop();M.tick();if(i<2||V.has(i))continue;V.add(i);A.push(N[i].lo,N[i].hi);}return V.size;}
  if(joinFirst){
   let A=[...active].sort((a,b)=>{M.tick();return a-b});if(!A.length)A=[1];
   while(A.length>1){let B=[];for(let i=0;i<A.length;i+=2)B.push(i+1===A.length?A[i]:apply("and",A[i],A[i+1]));A=B;}
   wholeRoot=A[0];peak=Math.max(peak,size(wholeRoot));active.clear();absorb(wholeRoot);
  }
  for(const v of order){
   if(active.has(0)||!active.size)break;
   let bucket=[];for(const i of active){M.tick();if(S[i]&bit(v))bucket.push(i);}
   if(!bucket.length)continue;
   // Deterministic balanced join of the bucket. Canonical factors can be
   // reused regardless of their syntactic provenance.
   arrange(bucket,S,M,joinPolicy);
   for(const i of bucket)active.delete(i);
   let A=bucket.slice();while(A.length>1){let B=[];for(let i=0;i<A.length;i+=2)B.push(i+1===A.length?A[i]:apply("and",A[i],A[i+1]));A=B;}
   const joined=A[0],joinedNodes=size(joined);peak=Math.max(peak,joinedNodes);
   // All earlier coordinates are already abstracted. If v is still in
   // the support, it must be the first decision node.
   if(S[joined]&bit(v)&&N[joined]?.v!==v)throw Error("order");
   const after=N[joined]?.v===v?apply("or",N[joined].lo,N[joined].hi):joined;
   const afterNodes=after<2?0:size(after);stages.push({v,bucket,joined,after});absorb(after);stageStats.push({v,bucket:bucket.length,joinedNodes,afterNodes,allocated:N.length-2,work:M.work});
  }
  if(active.size&&!active.has(0))throw Error("residual");
  const status=active.has(0)?"UNSAT":"SAT";let witness=null;
  if(status==="SAT"){witness=Array(s.n).fill(0);function ev(i){while(i>=2){M.tick();let q=N[i];i=witness[q.v-1]?q.hi:q.lo;}return i;}
   for(let i=stages.length-1;i>=0;i--){const q=stages[i];if(!ev(q.joined))witness[q.v-1]=1;}
   for(const c of s.clauses)M.tick(c.length+1);if(!holds(s,witness))throw Error("witness");
  }
  const r={source:bind(s),status,policy,joinPolicy,joinFirst,wholeRoot,order,nodes:N,initial,stages,stageStats,witness,metrics:metrics()},a={};
  if(admission==="decision"&&status==="SAT"){
   const q={source:bind(s),status:"SAT",admission:"decision",witness,metrics:metrics()};
   if(!verifyDecision(s,q,work-M.work,a))return {status:"UNKNOWN",reason:"verification-cap",metrics:{...metrics(),verificationWork:a.work}};
   return {...q,metrics:{...metrics(),verificationWork:a.work,total:M.work+a.work}};
  }
  if(!verify(s,r,work-M.work,a))return {status:"UNKNOWN",reason:"verification-cap",metrics:{...metrics(),verificationWork:a.work}};
  return {...r,metrics:{...metrics(),verificationWork:a.work,total:M.work+a.work}};
 }catch(e){if(e.message==="work"||e instanceof RangeError)return {status:"UNKNOWN",reason:e instanceof RangeError?"stack-cap":"work",metrics:metrics()};throw e;}
}
function verify(s,r,work=contract(s),audit={}){
 const M=meter(work);try{
  if(!valid(s)||!Number.isSafeInteger(work)||work<0||work>contract(s)||r?.source!==bind(s)||!["SAT","UNSAT"].includes(r.status)||typeof r.joinFirst!=="boolean"||!["id","support"].includes(r.joinPolicy)||!Array.isArray(r.order)||!same(r.order.slice().sort((a,b)=>a-b),vars(s))||!Array.isArray(r.nodes)||r.nodes.length<2||r.nodes.length>contract(s)+2||r.nodes[0]!==null||r.nodes[1]!==null||!Array.isArray(r.stages)||r.stages.length>r.order.length)return false;
  const rank=new Map(r.order.map((v,i)=>[v,i])),N=r.nodes,K=new Map(),S=[0n,0n];
  for(let i=2;i<N.length;i++){M.tick();const q=N[i];if(!q||!rank.has(q.v)||![q.lo,q.hi].every(j=>Number.isInteger(j)&&j>=0&&j<i)||q.lo===q.hi||[q.lo,q.hi].some(j=>j>=2&&rank.get(N[j].v)<=rank.get(q.v)))return false;const k=q.v+":"+q.lo+":"+q.hi;if(K.has(k))return false;K.set(k,i);S.push(bit(q.v)|S[q.lo]|S[q.hi]);}
  function find(v,lo,hi){M.tick();if(lo===hi)return lo;const j=K.get(v+":"+lo+":"+hi);if(j===undefined)throw Error("missing node");return j;}
  const cache=new Map();
  // Independent Shannon replay, using truth tables for terminal cases.
  function op(kind,a,b){
   M.tick();if(a===b)return a;if(a>b)[a,b]=[b,a];
   if(a<2)return kind==="and"?(a===0?0:b):(a===1?1:b);
   let k=kind+":"+a+":"+b;if(cache.has(k))return cache.get(k);
   let j=rank.get(N[a].v),h=rank.get(N[b].v),v=r.order[Math.min(j,h)];
   const p=j<=h?[N[a].lo,N[a].hi]:[a,a],q=h<=j?[N[b].lo,N[b].hi]:[b,b];
   const z=find(v,op(kind,p[0],q[0]),op(kind,p[1],q[1]));cache.set(k,z);return z;
  }
  let active=new Set();function add(z){M.tick();if(z===0){active.clear();active.add(0);}else if(z!==1&&!active.has(0))active.add(z);}
  const I=[];for(const c of s.clauses){M.tick(c.length+1);let z=0;for(const l of c)z=op("or",z,find(Math.abs(l),Number(l<0),Number(l>0)));I.push(z);add(z);}
  if(!same(I,r.initial))return false;
  if(r.joinFirst){let layer=[...active].sort((a,b)=>{M.tick();return a-b});if(!layer.length)layer=[1];
   while(layer.length>1){let next=[];for(let i=0;i<layer.length;i+=2)next.push(i+1===layer.length?layer[i]:op("and",layer[i],layer[i+1]));layer=next;}
   if(layer[0]!==r.wholeRoot)return false;active.clear();add(layer[0]);
  }else if(r.wholeRoot!==null)return false;
  let j=0;
  for(const v of r.order){
   if(active.has(0)||!active.size)break;
   const B=[];for(const a of active){M.tick();if(S[a]&bit(v))B.push(a);}if(!B.length)continue;
   arrange(B,S,M,r.joinPolicy);const st=r.stages[j++];if(!st||st.v!==v||!same(B,st.bucket))return false;for(const a of B)active.delete(a);
   let layer=B;while(layer.length>1){let next=[];for(let k=0;k<layer.length;k+=2)next.push(k+1===layer.length?layer[k]:op("and",layer[k],layer[k+1]));layer=next;}
   const z=layer[0];if(z!==st.joined||S[z]&bit(v)&&N[z]?.v!==v)return false;
   const after=N[z]?.v===v?op("or",N[z].lo,N[z].hi):z;if(after!==st.after||S[after]&bit(v))return false;add(after);
  }
  if(j!==r.stages.length)return false;
  if(r.status==="UNSAT")return active.has(0)&&r.witness===null;
  for(const c of s.clauses)M.tick(c.length+1);
  return active.size===0&&holds(s,r.witness);
 }catch{return false;}finally{audit.work=M.work;}
}
function verifyDecision(s,r,work=contract(s),audit={}){
 if(r?.status==="UNSAT")return verify(s,r,work,audit);
 const M=meter(work);try{if(!valid(s)||!Number.isSafeInteger(work)||work<0||work>contract(s)||r?.source!==bind(s)||r.status!=="SAT")return false;M.tick(s.n);for(const c of s.clauses)M.tick(c.length+1);return holds(s,r.witness);}catch{return false;}finally{audit.work=M.work;}
}
return {run,verify,verifyDecision,length,contract};
}
module.exports=makeQuotient();
