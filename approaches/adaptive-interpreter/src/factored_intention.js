// SG-031B: exact factorized existential Grounds under a fixed polynomial charged-work contract.
function makeFactored(){
"use strict";
const valid=s=>s?.kind==="cnf"&&Number.isInteger(s.n)&&s.n>=1&&s.n<=4096&&Array.isArray(s.clauses)&&s.clauses.length<=50000&&s.clauses.every(c=>Array.isArray(c)&&c.length<=3&&c.every(l=>Number.isInteger(l)&&l&&Math.abs(l)<=s.n));
const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),bind=s=>JSON.stringify(s);
const holds=(s,w)=>Array.isArray(w)&&w.length===s.n&&w.every(b=>b===0||b===1)&&s.clauses.every(c=>c.some(l=>w[Math.abs(l)-1]===Number(l>0)));
const bit=v=>1n<<BigInt(v-1),vars=s=>[...new Set(s.clauses.flat().map(Math.abs))].sort((a,b)=>a-b);
const length=s=>1+s.n+s.clauses.reduce((a,c)=>a+c.length+1,0);
const contract=s=>Math.min(20000000,16*length(s)**2);
function meter(cap){return {work:0,tick(n=1){if(this.work+n>cap)throw Error("work");this.work+=n;}}}
function fold(A,op,identity){if(!A.length)return identity;while(A.length>1){let B=[];for(let i=0;i<A.length;i+=2)B.push(i+1===A.length?A[i]:op(A[i],A[i+1]));A=B;}return A[0];}
function run(s,{policy="occurrence",work=contract(s)}={}){
 if(!valid(s)||!["occurrence","forward"].includes(policy)||!Number.isSafeInteger(work)||work<0||work>contract(s))throw Error("contract");
 const M=meter(work),N=[{op:"false"},{op:"true"}],S=[0n,0n],K=new Map(),stages=[];let root=null,cofactors=0,distributed=0;
 function literal(l){M.tick();let k="l:"+l;if(K.has(k))return K.get(k);let j=N.length;N.push({op:"lit",l});S.push(bit(Math.abs(l)));K.set(k,j);return j;}
 function make(op,a,b){M.tick();if(a===b)return a;if(op==="and"){if(a===0||b===0)return 0;if(a===1)return b;if(b===1)return a;}else{if(a===1||b===1)return 1;if(a===0)return b;if(b===0)return a;}
  if(N[a].op==="lit"&&N[b].op==="lit"&&N[a].l===-N[b].l)return op==="and"?0:1;
  if(a>b)[a,b]=[b,a];const k=op+":"+a+":"+b;if(K.has(k))return K.get(k);const i=N.length;N.push({op,a,b});S.push(S[a]|S[b]);K.set(k,i);return i;}
 function restricted(i,v,b,m){M.tick();if(!(S[i]&bit(v)))return i;if(m.has(i))return m.get(i);let q=N[i],j=q.op==="lit"?Number(b===Number(q.l>0)):make(q.op,restricted(q.a,v,b,m),restricted(q.b,v,b,m));m.set(i,j);return j;}
 function eliminate(i,v,m,lo,hi){M.tick();if(!(S[i]&bit(v)))return i;if(m.has(i))return m.get(i);const q=N[i];let j;
  if(q.op==="lit")j=1;
  else if(q.op==="or"){distributed++;j=make("or",eliminate(q.a,v,m,lo,hi),eliminate(q.b,v,m,lo,hi));}
  else if(!(S[q.a]&bit(v))){distributed++;j=make("and",q.a,eliminate(q.b,v,m,lo,hi));}
  else if(!(S[q.b]&bit(v))){distributed++;j=make("and",eliminate(q.a,v,m,lo,hi),q.b);}
  else{cofactors++;j=make("or",restricted(i,v,0,lo),restricted(i,v,1,hi));}
  m.set(i,j);return j;
 }
 function evaluate(i,w,m){M.tick();if(m.has(i))return m.get(i);const q=N[i];const x=i<2?i:q.op==="lit"?Number(w[Math.abs(q.l)-1]===Number(q.l>0)):q.op==="and"?evaluate(q.a,w,m)&evaluate(q.b,w,m):evaluate(q.a,w,m)|evaluate(q.b,w,m);m.set(i,x);return x;}
 try{
  let count=new Map();const clauses=s.clauses.map(c=>{for(const l of c){M.tick();count.set(Math.abs(l),(count.get(Math.abs(l))||0)+1);}return fold(c.map(literal),(a,b)=>make("or",a,b),0);});
  root=fold(clauses,(a,b)=>make("and",a,b),1);const initial=root;
  const order=vars(s);if(policy==="occurrence")order.sort((a,b)=>count.get(a)-count.get(b)||a-b);
  for(const v of order){if(root<2)break;const before=root;root=eliminate(root,v,new Map(),new Map(),new Map());stages.push({v,before,after:root});}
  if(root>1)throw Error("incomplete");
  let witness=null,status=root===0?"UNSAT":"SAT";
  if(status==="SAT"){witness=Array(s.n).fill(0);for(let j=stages.length-1;j>=0;j--){let {v,before}=stages[j];if(!evaluate(before,witness,new Map()))witness[v-1]=1;}for(const c of s.clauses)M.tick(c.length+1);if(!holds(s,witness))throw Error("witness");}
  const r={source:bind(s),status,policy,nodes:N,initial,stages,root,witness,metrics:{work:M.work,nodes:N.length,stages:stages.length,cofactors,distributed,contract:contract(s)}},a={};
  if(!verify(s,r,work-M.work,a))return {status:"UNKNOWN",reason:"verification-cap",metrics:{...r.metrics,verificationWork:a.work}};
  return {...r,metrics:{...r.metrics,verificationWork:a.work,total:M.work+a.work}};
 }catch(e){if(e.message==="work"||e instanceof RangeError)return {status:"UNKNOWN",reason:e instanceof RangeError?"stack-cap":"work",metrics:{work:M.work,nodes:N.length,stages:stages.length,cofactors,distributed,contract:contract(s)}};throw e;}
}
function verify(s,r,work=contract(s),audit={}){
 let M=meter(work);try{
  if(!valid(s)||!Number.isSafeInteger(work)||work<0||work>contract(s)||r?.source!==bind(s)||!["SAT","UNSAT"].includes(r.status)||!Array.isArray(r.nodes)||r.nodes.length<2||r.nodes.length>contract(s)+2||!Array.isArray(r.stages)||r.stages.length>s.n)return false;
  const N=r.nodes,S=[0n,0n],K=new Map();if(!same(N.slice(0,2),[{op:"false"},{op:"true"}]))return false;
  for(let i=2;i<N.length;i++){M.tick();const q=N[i];let k;if(q.op==="lit"){if(!Number.isInteger(q.l)||q.l===0||Math.abs(q.l)>s.n)return false;k="l:"+q.l;S.push(bit(Math.abs(q.l)));}
   else{if(!["and","or"].includes(q.op)||!Number.isInteger(q.a)||!Number.isInteger(q.b)||q.a<0||q.a>=q.b||q.b>=i||q.a<2||N[q.a].op==="lit"&&N[q.b].op==="lit"&&N[q.a].l===-N[q.b].l)return false;k=q.op+":"+q.a+":"+q.b;S.push(S[q.a]|S[q.b]);}
   if(K.has(k))return false;K.set(k,i);
  }
  function lookup(op,a,b){M.tick();if(a===b)return a;const annihilator=op==="and"?0:1,identity=1-annihilator;if(a===annihilator||b===annihilator)return annihilator;if(a===identity)return b;if(b===identity)return a;
   if(N[a].op==="lit"&&N[b].op==="lit"&&N[a].l+N[b].l===0)return annihilator;
   let j=K.get(op+":"+Math.min(a,b)+":"+Math.max(a,b));if(j===undefined)throw Error("missing gate");return j;
  }
  const initial=fold(s.clauses.map(c=>fold(c.map(l=>{M.tick();const i=K.get("l:"+l);if(i===undefined)throw Error("literal");return i;}),(a,b)=>lookup("or",a,b),0)),(a,b)=>lookup("and",a,b),1);
  if(initial!==r.initial)return false;
  let root=initial,seen=new Set();
  for(const st of r.stages){const v=st.v;if(!Number.isInteger(v)||v<1||v>s.n||seen.has(v)||st.before!==root||root<2)return false;seen.add(v);
   const A=new Map(),B=[new Map(),new Map()];
   function restrict(i,b){M.tick();if(!(S[i]&bit(v)))return i;if(B[b].has(i))return B[b].get(i);const q=N[i];const j=q.op==="lit"?Number((q.l>0)===Boolean(b)):lookup(q.op,restrict(q.a,b),restrict(q.b,b));B[b].set(i,j);return j;}
   function abstraction(i){M.tick();if(!(S[i]&bit(v)))return i;if(A.has(i))return A.get(i);const q=N[i];let j;if(q.op==="lit")j=1;else if(q.op==="or")j=lookup("or",abstraction(q.a),abstraction(q.b));else if(!(S[q.a]&bit(v)))j=lookup("and",q.a,abstraction(q.b));else if(!(S[q.b]&bit(v)))j=lookup("and",abstraction(q.a),q.b);else j=lookup("or",restrict(i,0),restrict(i,1));A.set(i,j);return j;}
   root=abstraction(root);if(root!==st.after||S[root]&bit(v))return false;
  }
  if(root!==r.root||root!==(r.status==="SAT"?1:0))return false;
  if(r.status==="SAT"){for(const c of s.clauses)M.tick(c.length+1);return holds(s,r.witness);}
  return r.witness===null;
 }catch{return false;}finally{audit.work=M.work;}
}
return {run,verify,length,contract};
}
module.exports=makeFactored();
