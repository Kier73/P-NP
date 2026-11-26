"use strict";
const {verifyQuotient,lift}=require("../008/quotient.js");
const {verifyCover,verifyBridge}=require("./cover.js");
function binary(s,{cap=3000000}={}){
 if(!Number.isSafeInteger(s.n)||s.n<0||!Array.isArray(s.clauses)||s.clauses.some(c=>!Array.isArray(c)||c.some(l=>!Number.isSafeInteger(l)||!l||Math.abs(l)>s.n)))throw Error("source");
 if(!Number.isSafeInteger(cap)||cap<0)throw Error("cap");let work=0,edges=0;
 const tick=(k=1)=>{if(work+k>cap)throw Error("work");work+=k;};
 const out=(status,extra={})=>({status,work,edges,...extra});
 try{
 const N=2*s.n;tick(N);const G=Array.from({length:N},()=>[]),R=Array.from({length:N},()=>[]);
 const ix=l=>2*(Math.abs(l)-1)+Number(l>0),lit=i=>(i%2?1:-1)*(Math.floor(i/2)+1);
 const add=(u,v,id)=>{tick();G[u].push({v,id});R[v].push({v:u,id});edges++;};
 for(let i=0;i<s.clauses.length;i++){const c=[...new Set(s.clauses[i])];tick(c.length+1);if(c.some(l=>c.includes(-l)))continue;if(!c.length)return out("UNSAT",{certificate:{kind:"empty",source:i}});if(c.length>2)continue;const a=ix(c[0]),b=ix(c.at(-1));add(a^1,b,i);if(a!==b)add(b^1,a,i);}
 const seen=new Set(),order=[];for(let v=0;v<N;v++){tick();if(seen.has(v))continue;seen.add(v);const Q=[[v,0]];while(Q.length){tick();const e=Q.at(-1);if(e[1]===G[e[0]].length){order.push(e[0]);Q.pop();continue;}const u=G[e[0]][e[1]++].v;if(!seen.has(u)){seen.add(u);Q.push([u,0]);}}}
 const C=Array(N).fill(-1);let id=0;for(let k=order.length-1;k>=0;k--){tick();const v=order[k];if(C[v]>=0)continue;C[v]=id;const Q=[v];for(let j=0;j<Q.length;j++)for(const e of R[Q[j]]){tick();if(C[e.v]<0){C[e.v]=id;Q.push(e.v);}}id++;}
 function path(a,b){const Q=[a],prev=new Map([[a,null]]);for(let j=0;j<Q.length&&!prev.has(b);j++)for(const e of G[Q[j]]){tick();if(C[e.v]!==C[a]||prev.has(e.v))continue;prev.set(e.v,{u:Q[j],id:e.id});Q.push(e.v);}if(!prev.has(b))throw Error("scc");const p=[];for(let v=b;v!==a;){const e=prev.get(v);tick();p.push({from:lit(e.u),to:lit(v),source:e.id});v=e.u;}return p.reverse();}
 for(let v=0;v<s.n;v++){tick();if(C[2*v]===C[2*v+1])return out("UNSAT",{certificate:{kind:"paths",variable:v+1,forward:path(2*v,2*v+1),backward:path(2*v+1,2*v)}});}
 const witness=Array.from({length:s.n},(_,v)=>Number(C[2*v+1]>C[2*v]));tick(s.n);
 if(s.clauses.every(c=>{tick(c.length+1);return c.some(l=>witness[Math.abs(l)-1]===Number(l>0));}))return out("SAT",{witness});
 return out("UNKNOWN");
 }catch(e){if(e.message!=="work")throw e;return out("UNKNOWN");}
}
function verifyBinary(s,r){
 if(r.status==="SAT")return Array.isArray(r.witness)&&r.witness.length===s.n&&r.witness.every(b=>b===0||b===1)&&s.clauses.every(c=>c.some(l=>r.witness[Math.abs(l)-1]===Number(l>0)));
 if(r.status!=="UNSAT")return false;const p=r.certificate;
 try{
 if(p.kind==="empty")return Number.isInteger(p.source)&&p.source>=0&&p.source<s.clauses.length&&s.clauses[p.source].length===0;
 if(p.kind!=="paths"||!Number.isInteger(p.variable)||p.variable<1||p.variable>s.n)return false;
 const check=(steps,a,b)=>{if(!Array.isArray(steps)||!steps.length)return false;let x=a;for(const e of steps){if(e.from!==x||!Number.isInteger(e.to)||!e.to||Math.abs(e.to)>s.n||!Number.isInteger(e.source)||e.source<0||e.source>=s.clauses.length)return false;const c=[...new Set(s.clauses[e.source])],expected=[...new Set([-e.from,e.to])];if(c.length!==expected.length||!c.every(l=>expected.includes(l)))return false;x=e.to;}return x===b;};
 return check(p.forward,-p.variable,p.variable)&&check(p.backward,p.variable,-p.variable);
 }catch{return false;}
}
function terminalPath(s,p){
 let current=s,steps=[];
 const append=history=>{for(const q of history){if(q.status!=="QUOTIENT"||!verifyQuotient(current,q))throw Error("path");steps.push({source:current,q});current=q.source;}};
 append(p.prior.prior.history);
 if(p.cover?.status==="EXTENDED"&&p.next){
 if(!verifyCover(current,p.cover))throw Error("cover");current=p.cover.source;append(p.next.prior.history);}
 return {current,steps};
}
function finish(s,p,{cap=3000000}={}){
 if(!Number.isSafeInteger(cap)||cap<0||!Number.isSafeInteger(p.work)||p.work<0||p.work>cap)throw Error("cap");
 if(p.status!=="UNKNOWN"){if(!verifyBridge(s,p))throw Error("prior");return {status:p.status,work:p.work,prior:p,terminal:"prior",witness:p.witness??null};}
 let work=p.work;const {current,steps}=terminalPath(s,p),r=binary(current,{cap:cap-work});work+=r.work;
 const out=(status,extra={})=>({status,work,prior:p,binary:r,...extra});
 if(r.status==="UNKNOWN")return out("UNKNOWN");if(!verifyBinary(current,r))throw Error("binary replay");
 if(r.status==="UNSAT")return out("UNSAT",{terminal:"binary"});
 let w=r.witness;for(let i=steps.length-1;i>=0;i--){const x=lift(steps[i].source,steps[i].q,w,cap-work);work+=x.work;if(!x.witness)return out("UNKNOWN");w=x.witness;}
 return out("SAT",{terminal:"binary",witness:w});
}
function verifyFinish(s,r){
 if(r.status==="SAT")return Array.isArray(r.witness)&&r.witness.length===s.n&&r.witness.every(b=>b===0||b===1)&&s.clauses.every(c=>c.some(l=>r.witness[Math.abs(l)-1]===Number(l>0)));
 if(r.status!=="UNSAT")return false;try{if(r.terminal==="prior")return r.prior.status==="UNSAT"&&verifyBridge(s,r.prior);return r.terminal==="binary"&&r.binary.status==="UNSAT"&&verifyBinary(terminalPath(s,r.prior).current,r.binary);}catch{return false;}
}
module.exports={binary,verifyBinary,terminalPath,finish,verifyFinish};
