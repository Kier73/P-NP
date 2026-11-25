// SG-036: failure-derived algorithm-space constraints and exact Horn-fiber compilation.
function makeLanguage(P,H,R){
"use strict";
const valid=s=>s?.kind==="cnf"&&Number.isInteger(s.n)&&s.n>=1&&s.n<=4096&&Array.isArray(s.clauses)&&s.clauses.length<=50000&&s.clauses.every(c=>Array.isArray(c)&&c.length<=3&&c.every(l=>Number.isInteger(l)&&l&&Math.abs(l)<=s.n));
const bind=s=>JSON.stringify({kind:s.kind,n:s.n,clauses:s.clauses}),same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const norm=c=>[...new Set(c)].sort((a,b)=>a-b),taut=c=>c.some(l=>c.includes(-l));
const bitOK=(a,n)=>Array.isArray(a)&&a.length===n&&a.every(x=>x===0||x===1);
const vtx=l=>2*(Math.abs(l)-1)+Number(l<0),lit=i=>Math.floor(i/2)+1,neg=i=>i^1;
function meter(cap){return{work:0,tick(k=1){if(this.work+k>cap)throw Error("work");this.work+=k;}}}
function normalize(s,M){const C=[];for(let i=0;i<s.clauses.length;i++){const c=norm(s.clauses[i]);M.tick(s.clauses[i].length+1);if(!taut(c))C.push({id:i,c});}return C;}
// r_v=1 means complement the source coordinate. A literal l is positive
// after renaming iff r_v equals [l<0]. Each pair in a clause forbids both
// being positive. The resulting 2-SAT implication graph is exact.
function analyze(s,C,removed,M){
 const N=2*s.n,G=Array.from({length:N},()=>[]),T=Array.from({length:N},()=>[]);M.tick(N);
 function edge(a,b,id){M.tick();G[a].push({to:b,id});T[b].push(a);}
 for(const {id,c} of C){M.tick(c.length+1);const d=c.filter(l=>!removed.has(Math.abs(l)));for(let i=0;i<d.length;i++)for(let j=i+1;j<d.length;j++){const a=vtx(d[i]),b=vtx(d[j]);edge(a,neg(b),id);edge(b,neg(a),id);}}
 const seen=new Uint8Array(N),order=[];
 for(let root=0;root<N;root++){M.tick();if(seen[root])continue;seen[root]=1;const stack=[[root,0]];while(stack.length){M.tick();const top=stack.at(-1),u=top[0];if(top[1]<G[u].length){let v=G[u][top[1]++].to;if(!seen[v]){seen[v]=1;stack.push([v,0]);}}else{order.push(u);stack.pop();}}}
 const comp=new Int32Array(N);comp.fill(-1);let k=0;
 for(let i=N-1;i>=0;i--){let root=order[i];M.tick();if(comp[root]>=0)continue;comp[root]=k;const Q=[root];for(let j=0;j<Q.length;j++){const u=Q[j];for(let v of T[u]){M.tick();if(comp[v]<0){comp[v]=k;Q.push(v);}}}k++;}
 function path(a,b){const pred=new Map([[a,null]]),Q=[a];for(let h=0;h<Q.length;h++){let u=Q[h];if(u===b)break;for(const e of G[u]){M.tick();if(comp[e.to]!==comp[a]||pred.has(e.to))continue;pred.set(e.to,{from:u,to:e.to,id:e.id});Q.push(e.to);}}if(!pred.has(b))throw Error("scc");const out=[];for(let u=b;u!==a;){const e=pred.get(u);out.push(e);u=e.from;}return out.reverse();}
 for(let v=1;v<=s.n;v++){M.tick();const u=2*(v-1);if(removed.has(v)||comp[u]!==comp[u+1])continue;const paths=[path(u,u+1),path(u+1,u)],support=[...new Set(paths.flatMap(p=>p.flatMap(e=>[lit(e.from),lit(e.to)])))].sort((a,b)=>a-b);return {kind:"obstruction",v,paths,support};}
 const signs=Array.from({length:s.n},(_,i)=>Number(comp[2*i+1]>comp[2*i]));M.tick(s.n);
 // comp order is checked semantically, not trusted.
 for(const {c} of C){M.tick(c.length+1);if(c.filter(l=>!removed.has(Math.abs(l))&&(l>0)!==Boolean(signs[Math.abs(l)-1])).length>1)throw Error("orientation");}
 return {kind:"horn",signs};
}
function coreCheck(s,o,removed,M){
 if(o?.kind!=="obstruction"||!Number.isInteger(o.v)||o.v<1||o.v>s.n||removed.has(o.v)||!Array.isArray(o.paths)||o.paths.length!==2)return false;
 const u=2*(o.v-1),support=new Set();
 for(let j=0;j<2;j++){const path=o.paths[j];if(!Array.isArray(path)||!path.length||path.length>2*s.n)return false;let a=u^j;
 for(const e of path){M.tick();if(!e||e.from!==a||!Number.isInteger(e.to)||e.to<0||e.to>=2*s.n||!Number.isInteger(e.id)||e.id<0||e.id>=s.clauses.length)return false;
 const c=norm(s.clauses[e.id]);M.tick(c.length+1);if(taut(c)||lit(a)===lit(e.to)||removed.has(lit(a))||removed.has(lit(e.to))||!c.some(l=>vtx(l)===a)||!c.some(l=>vtx(l)===neg(e.to)))return false;
 support.add(lit(a));support.add(lit(e.to));a=e.to;
 }if(a!==(u^(j^1)))return false;}
 return same([...support].sort((a,b)=>a-b),o.support);
}
function checkHorn(s,removed,signs,M){
 if(!bitOK(signs,s.n))return false;
 for(const raw of s.clauses){M.tick(raw.length+1);const c=norm(raw);if(taut(c))continue;let n=0;for(const l of c)if(!removed.has(Math.abs(l))&&(l>0)!==Boolean(signs[Math.abs(l)-1]))n++;if(n>1)return false;}
 return true;
}
// Compile one exact Horn fiber and run its least fixed point. Each row
// encodes body -> head (head=0 denotes contradiction).
function fiber(s,C,backdoor,signs,mask,M){
 const fixed=new Map(backdoor.map((v,i)=>[v,(mask>>i)&1])),rules=[],occ=Array.from({length:s.n+1},()=>[]),value=new Uint8Array(s.n+1),queue=[],why=new Int32Array(s.n+1);why.fill(-1);M.tick(s.n);
 function put(v,id){if(!value[v]){M.tick();value[v]=1;why[v]=id;queue.push(v);}}
 for(const {id,c} of C){M.tick(c.length+1);if(c.some(l=>fixed.has(Math.abs(l))&&fixed.get(Math.abs(l))===Number(l>0)))continue;
 let head=0,body=[];for(const l of c){let v=Math.abs(l);if(fixed.has(v))continue;if((l>0)!==Boolean(signs[v-1])){if(head)throw Error("not horn");head=v;}else body.push(v);}
 const j=rules.length;rules.push({id,head,body,left:body.length});for(const v of body){M.tick();occ[v].push(j);}
 if(!body.length){if(!head)return {kind:"contradiction",trace:[],clause:id};put(head,j);}
 }
 function close(j){const needed=new Set(),todo=[...rules[j].body];while(todo.length){let v=todo.pop();M.tick();if(needed.has(v))continue;needed.add(v);const q=rules[why[v]];if(!q)throw Error("reason");todo.push(...q.body);}
 const trace=[];for(const v of queue){M.tick();if(needed.has(v))trace.push(rules[why[v]].id);}return {kind:"contradiction",trace,clause:rules[j].id};}
 for(let i=0;i<queue.length;i++){let v=queue[i];for(let j of occ[v]){M.tick();const q=rules[j];if(--q.left===0){if(!q.head)return close(j);put(q.head,j);}}}
 M.tick(s.n);return {kind:"witness",witness:Array.from({length:s.n},(_,i)=>fixed.has(i+1)?fixed.get(i+1):value[i+1]^signs[i])};
}
function verify(s,r,work=P.cap(s),audit={}){
 const M=meter(work);try{
 if(!valid(s)||!Number.isSafeInteger(work)||work<0||work>P.cap(s)||r?.source!==bind(s))return false;
 if(r.status==="SAT"){M.tick(s.n);if(!bitOK(r.witness,s.n))return false;for(const c of s.clauses){M.tick(c.length+1);if(!c.some(l=>r.witness[Math.abs(l)-1]===Number(l>0)))return false;}return true;}
 if(r.status==="OBSTRUCTION"){const removed=new Set();if(!Array.isArray(r.cores)||!r.cores.length||r.cores.length>s.n||r.lower!==r.cores.length)return false;for(const o of r.cores){if(!coreCheck(s,o,removed,M))return false;for(const v of o.support)removed.add(v);}return true;}
 if(r.status!=="UNSAT"||!Array.isArray(r.backdoor)||r.backdoor.length>20||!r.backdoor.every((v,i)=>Number.isInteger(v)&&v>=1&&v<=s.n&&(!i||v>r.backdoor[i-1]))||!checkHorn(s,new Set(r.backdoor),r.signs,M)||!Array.isArray(r.fibers)||r.fibers.length!==2**r.backdoor.length)return false;
 // independent direct Horn rule replay, without producer occurrence lists.
 for(let mask=0;mask<r.fibers.length;mask++){const q=r.fibers[mask],fixed=new Map(r.backdoor.map((v,i)=>[v,(mask>>i)&1])),yes=new Set();M.tick(r.backdoor.length+1);
 function rule(id){if(!Number.isInteger(id)||id<0||id>=s.clauses.length)throw Error("clause");const c=norm(s.clauses[id]);M.tick(c.length+1);if(taut(c))throw Error("taut");let head=0;
 for(const l of c){const v=Math.abs(l);if(fixed.has(v)){if(fixed.get(v)===Number(l>0))throw Error("satisfied");continue;}if((l>0)!==Boolean(r.signs[v-1])){if(head)throw Error("head");head=v;}else if(!yes.has(v))throw Error("body");}return head;}
 if(q?.kind!=="contradiction"||!Array.isArray(q.trace)||q.trace.length>s.n)return false;for(const id of q.trace){const v=rule(id);if(!v||yes.has(v))return false;yes.add(v);}if(rule(q.clause)!==0)return false;
 }
 return true;
 }catch{return false;}finally{audit.work=M.work;}
}
function run(s,{work=P.cap(s),maxBackdoor=Math.min(12,Math.floor(Math.log2(P.length(s)))),mode="learn",stopAfter=s.n}={}){
 if(!valid(s)||!Number.isSafeInteger(work)||work<0||work>P.cap(s)||!Number.isInteger(maxBackdoor)||maxBackdoor<0||maxBackdoor>20||!["learn","packing"].includes(mode)||!Number.isInteger(stopAfter)||stopAfter<1||stopAfter>s.n)throw Error("options");
 const M=meter(work),removed=new Set(),cores=[],steps=[];let analyses=0,fibers=0;const source=bind(s),metrics=()=>({work:M.work,analyses,fibers,steps});
 function finish(r){const a={};if(!verify(s,r,work-M.work,a))return {status:"UNKNOWN",reason:"verification-cap",metrics:{...metrics(),verification:a.work,total:M.work+a.work}};return {...r,metrics:{...metrics(),verification:a.work,total:M.work+a.work}};}
 try{const C=normalize(s,M),degree=new Int32Array(s.n+1);for(const {c} of C)for(const l of c){M.tick();degree[Math.abs(l)]++;}
 while(true){const a=analyze(s,C,removed,M);analyses++;
 if(a.kind==="horn"){
  if(mode==="packing"){if(!cores.length)return {status:"UNKNOWN",reason:"already-horn",metrics:{...metrics(),total:M.work}};return finish({source,status:"OBSTRUCTION",cores,lower:cores.length});}
  const backdoor=[...removed].sort((a,b)=>a-b),rows=[];
  for(let mask=0;mask<2**backdoor.length;mask++){M.tick();const f=fiber(s,C,backdoor,a.signs,mask,M);fibers++;if(f.kind==="witness")return finish({source,status:"SAT",method:"horn-backdoor",witness:f.witness,backdoor,signs:a.signs,obstructions:cores});rows.push(f);}
  return finish({source,status:"UNSAT",method:"horn-backdoor",backdoor,signs:a.signs,fibers:rows,obstructions:cores});
 }
 if(mode==="packing"){cores.push(a);for(const v of a.support)removed.add(v);steps.push({support:a.support});if(cores.length>=stopAfter)return finish({source,status:"OBSTRUCTION",cores,lower:cores.length});continue;}
 // Core is an exact necessary condition on a deletion backdoor:
 // it must hit at least one variable on the two contradictory paths.
 if(removed.size===maxBackdoor)return {status:"UNKNOWN",reason:"backdoor-cap",obstructions:[...cores,a],backdoor:[...removed],metrics:{...metrics(),total:M.work}};
 if(!coreCheck(s,a,removed,M))throw Error("core qualification");
 cores.push(a);let v=0;for(const u of a.support){M.tick();if(!v||degree[u]>degree[v]||degree[u]===degree[v]&&u<v)v=u;}removed.add(v);steps.push({support:a.support,chosen:v});
 }
 }catch(e){if(e.message!=="work")throw e;return {status:"UNKNOWN",reason:"work",metrics:{...metrics(),total:M.work}};}
}
// A failure in the witness language triggers an actual new algorithm
// (compiled Horn fibers) rather than a larger search allowance.
function navigate(s,{work=P.cap(s),seed=33033}={}){
 if(!valid(s)||!Number.isSafeInteger(work)||work<0||work>P.cap(s))throw Error("options");
 const p=H.repair(s,Math.floor(work/16),seed),attempts=[{method:"weighted-potential",status:p.status,...p.metrics}],reserve=P.length(s)-1;
 if(p.status==="SAT"){const a={},q={source:bind(s),status:"SAT",witness:p.witness};const yes=verify(s,q,work-p.metrics.work,a);return {status:yes?"SAT":"UNKNOWN",...(yes?q:{reason:"verification-cap"}),metrics:{total:p.metrics.work+a.work,attempts,verification:a.work}};}
 const r=run(s,{work:Math.max(0,work-p.metrics.work)});attempts.push({method:"obstruction-compiled-horn",status:r.status,reason:r.reason??null,...r.metrics});return {...r,metrics:{...r.metrics,total:p.metrics.work+r.metrics.total,attempts}};
}
return {run,verify,navigate};
}
module.exports=makeLanguage(require('./intention_portfolio.js'),require('./residual_potential.js'),require('./radius_ground.js'));
