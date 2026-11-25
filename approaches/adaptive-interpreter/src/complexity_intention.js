// SG-031: universal complexity-constrained witness circuit and counterexample observer.
function makeIntention(C){
"use strict";
const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),canon=c=>[...new Set(c)].sort((a,b)=>Math.abs(a)-Math.abs(b)||a-b),key=c=>c.join(","),taut=c=>c.some(l=>c.includes(-l));
const valid=s=>s?.kind==="cnf"&&Number.isInteger(s.n)&&s.n>=1&&s.n<=4096&&Array.isArray(s.clauses)&&s.clauses.length<=50000&&s.clauses.every(c=>Array.isArray(c)&&c.length<=3&&c.every(l=>Number.isInteger(l)&&l&&Math.abs(l)<=s.n));
const holds=(s,w)=>Array.isArray(w)&&w.length===s.n&&w.every(b=>b===0||b===1)&&s.clauses.every(c=>c.some(l=>w[Math.abs(l)-1]===Number(l>0)));
function universe(n){
 if(!Number.isInteger(n)||n<1||n>16)throw Error("dimension");
 let out=[[]];function visit(v,c){if(c.length===3)return;for(let j=v;j<=n;j++)for(let l of [-j,j]){const a=[...c,l];out.push(a);visit(j+1,a);}}visit(1,[]);return out;
}
// Fixed policy, no instance-specific advice: width, route templates and a
// gate cap polynomial in the padded dense input size. This is a finite
// circuit experiment; the general algorithmic bound is analyzed separately.
function compile(n,{width=3,routes=["forward"],factor=32,degree=2}={}){
 if(!Number.isInteger(width)||width<1||width>4||!Array.isArray(routes)||!routes.length||routes.length>4||new Set(routes).size!==routes.length||!routes.every(r=>["forward","reverse","odd-first","even-first"].includes(r))||!Number.isSafeInteger(factor)||factor<1||factor>1024||!Number.isInteger(degree)||degree<1||degree>4)throw Error("contract");
 const U=universe(n),N=U.length,cap=Math.min(100000,factor*N**degree),gates=[],intern=new Map();
 // Literals 1..N are formula clause-presence bits. N+1 is true;
 // its negation is false. Gate output ids are monotonically allocated.
 const T=N+1,F=-T;
 let steps=0,wide=0,retained=0;
 const tick=()=>{if(++steps>cap)throw Error("construction-cap");};
 function gate(op,a,b){
  tick();if(a===b)return a;if(a===-b)return op==="and"?F:T;
  if(op==="and"){if(a===F||b===F)return F;if(a===T)return b;if(b===T)return a;}
  else{if(a===T||b===T)return T;if(a===F)return b;if(b===F)return a;}
  if(a>b)[a,b]=[b,a];const k=op+":"+a+":"+b;
  if(intern.has(k))return intern.get(k);
  if(gates.length>=cap)throw Error("gate-cap");
  let v=T+gates.length+1;gates.push({op,a,b});intern.set(k,v);return v;
 }
 const and=(a,b)=>gate("and",a,b),or=(a,b)=>gate("or",a,b),fold=(op,A)=>A.reduce(op,op===and?T:F);
 function order(r){let V=Array.from({length:n},(_,i)=>i+1);if(r==="reverse")return V.reverse();if(r==="odd-first"||r==="even-first"){let p=r==="odd-first"?1:0;return V.sort((a,b)=>Number(b%2===p)-Number(a%2===p)||a-b);}return V;}
 const path=[],initial=U.map((c,i)=>({c,f:i+1}));
 try{
  for(const route of routes){
   let A=initial.slice(),stages=[],dropped=[];
   for(const v of order(route)){
    const P=[],M=[],R=new Map();
    for(const e of A){tick();if(e.c.includes(v))P.push(e);else if(e.c.includes(-v))M.push(e);else R.set(key(e.c),e);}
    stages.push({v,P,M});
    for(const a of P)for(const b of M){
     tick();const c=canon([...a.c.filter(l=>l!==v),...b.c.filter(l=>l!==-v)]);if(taut(c))continue;
     if(c.length>width){wide++;dropped.push({v,c,a:a.f,b:b.f});continue;}
     retained++;const k=key(c),old=R.get(k),f=and(a.f,b.f);R.set(k,{c,f:old?or(old.f,f):f});
    }
    A=[...R.values()];
   }
   let W=Array(n);
   function truth(l){const z=W[Math.abs(l)-1];if(z===undefined)throw Error("reverse order");return l>0?z:-z;}
   for(const {v,P} of stages.reverse()){
    const needs=P.map(e=>fold(and,[e.f,...e.c.filter(l=>l!==v).map(l=>-truth(l))]));
    W[v-1]=fold(or,needs);
   }
   const ok=fold(and,U.map((c,i)=>or(-(i+1),fold(or,c.map(l=>l>0?W[l-1]:-W[-l-1])))));
   path.push({route,outputs:W,ok,dropped});
  }
  // A route is accepted only if its reconstructed witness satisfies the
  // entire original formula. Mux picks first accepted route, or last.
  let W=path.at(-1).outputs;
  for(let i=path.length-2;i>=0;i--){const p=path[i];W=W.map((b,j)=>or(and(p.ok,p.outputs[j]),and(-p.ok,b)));}
  return {status:"compiled",n,policy:{width,routes:routes.slice(),factor,degree},universe:U,truth:T,gates,outputs:W,paths:path,metrics:{inputs:N,cap,steps,gates:gates.length,wide,retained}};
 }catch(e){if(["construction-cap","gate-cap"].includes(e.message))return {status:"UNKNOWN",reason:e.message,n,metrics:{inputs:N,cap,steps:Math.min(steps,cap),gates:gates.length,wide,retained}};throw e;}
}
function evaluate(g,mask){
 if(g.status!=="compiled"||!Array.isArray(mask)||mask.length!==g.universe.length||!mask.every(b=>b===0||b===1))throw Error("mask");
 let V=[0,...mask,1];const val=l=>l>0?V[l]:1-V[-l];
 for(const q of g.gates)V.push(q.op==="and"?val(q.a)&val(q.b):val(q.a)|val(q.b));
 return {witness:g.outputs.map(val),routes:g.paths.map(p=>({route:p.route,witness:p.outputs.map(val),valid:val(p.ok)===1,activeDropped:p.dropped.filter(d=>val(d.a)&&val(d.b)).map(d=>({v:d.v,clause:d.c}))}))};
}
function encode(g){
 // Counterexample formula: F(w)=1 AND F(A(F))=0. Its SAT witness
 // encodes an arbitrary 3-CNF formula, a satisfying assignment and an
 // invalid generated witness. Empty formula and empty clause are allowed.
 const N=g.universe.length,T=g.truth,clauses=[[T]];
 for(let i=0;i<g.gates.length;i++){const q=g.gates[i],v=T+i+1,a=q.a,b=q.b;
  if(q.op==="and")clauses.push([-v,a],[-v,b],[v,-a,-b]);else clauses.push([v,-a],[v,-b],[-v,a,b]);
 }
 let n=T+g.gates.length;const w=Array.from({length:g.n},()=>++n),bad=[];
 for(let i=0;i<N;i++){
  const c=g.universe[i],f=i+1;clauses.push([-f,...c.map(l=>Math.sign(l)*w[Math.abs(l)-1])]);
  const z=++n,parts=[f,...c.map(l=>-Math.sign(l)*g.outputs[Math.abs(l)-1])];
  for(const a of parts)clauses.push([-z,a]);clauses.push([z,...parts.map(a=>-a)]);bad.push(z);
 }
 let a=bad[0];for(let i=1;i<bad.length;i++){const b=bad[i],z=++n;clauses.push([-z,a,b],[z,-a],[z,-b]);a=z;}clauses.push([a]);
 return {source:{kind:"cnf",n,clauses},w};
}
function inspect(n,policy,{work=3000000,verification=10000000}={}){
 const g=compile(n,policy);if(g.status!=="compiled")return {status:"UNKNOWN",reason:g.reason,metrics:g.metrics};
 const {source,w}=encode(g);if(source.n>4096||source.clauses.length>50000)return {status:"UNKNOWN",reason:"miter-cap",metrics:{...g.metrics,miterVariables:source.n,miterClauses:source.clauses.length}};
 const r=C.solve(source,{work,verification}),metrics={...g.metrics,miterVariables:source.n,miterClauses:source.clauses.length,searchWork:r.metrics?.work??0,searchVerification:r.verificationWork??0};
 if(r.status!=="exact")return {status:"UNKNOWN",reason:r.reason,metrics};
 if(r.decision==="UNSAT"){const receipt={status:"finite-certified",n,policy:g.policy,proof:r,metrics};return verify(receipt,verification)?receipt:{status:"UNKNOWN",reason:"replay-refused",metrics};}
 const mask=r.witness.slice(0,g.universe.length),s={kind:"cnf",n,clauses:g.universe.filter((_,i)=>mask[i])},witness=w.map(v=>r.witness[v-1]),a=evaluate(g,mask);
 if(!holds(s,witness)||holds(s,a.witness))throw Error("miter");
 const receipt={status:"counterexample",n,policy:g.policy,source:s,witness,generated:a.witness,routes:a.routes,metrics};
 if(!verify(receipt,verification))throw Error("counterexample replay");return receipt;
}
function verify(r,verification=10000000){
 try{
  const g=compile(r.n,r.policy);if(g.status!=="compiled")return false;
  if(r.status==="finite-certified"){const {source}=encode(g);return r.proof?.decision==="UNSAT"&&C.verify(source,r.proof,verification);}
  if(r.status!=="counterexample"||!valid(r.source)||r.source.n!==r.n||!holds(r.source,r.witness))return false;
  const K=new Set(r.source.clauses.map(c=>key(canon(c))));if(r.source.clauses.some(c=>taut(c))||K.size!==r.source.clauses.length||!r.source.clauses.every(c=>g.universe.some(d=>key(d)===key(canon(c)))))return false;
  const a=evaluate(g,g.universe.map(c=>Number(K.has(key(c)))));
  return !holds(r.source,a.witness)&&same(r.generated,a.witness)&&same(r.routes,a.routes);
 }catch{return false;}
}
function apply(s,policy){
 if(!valid(s)||s.n>16)throw Error("source");const g=compile(s.n,policy);if(g.status!=="compiled")return g;
 const K=new Set(s.clauses.filter(c=>!taut(c)).map(c=>key(canon(c)))),a=evaluate(g,g.universe.map(c=>Number(K.has(key(c)))));
 return {status:holds(s,a.witness)?"SAT":"NO-CANDIDATE",witness:a.witness,routes:a.routes,metrics:g.metrics};
}
return {compile,evaluate,inspect,verify,apply,universe};
}
module.exports=makeIntention(require('./conflict_ground.js'));
