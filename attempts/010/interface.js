"use strict";
const {binary,verifyBinary}=require("../009/binary.js");
function interfaceGround(s,{cap=3000000}={}){
 if(!Number.isSafeInteger(s.n)||s.n<0||!Array.isArray(s.clauses)||s.clauses.some(c=>!Array.isArray(c)||c.length>3||c.some(l=>!Number.isSafeInteger(l)||!l||Math.abs(l)>s.n)))throw Error("source");
 if(!Number.isSafeInteger(cap)||cap<0)throw Error("cap");
 let work=0,visited=0;const tick=(k=1)=>{if(work+k>cap)throw Error("work");work+=k;};
 const clean=c=>[...new Set(c)].sort((a,b)=>a-b),taut=c=>c.some(l=>c.includes(-l));
 const B=[],T=[],I=new Set(),G=new Map(),receipts=[],known=new Set();
 try{
 for(let i=0;i<s.clauses.length;i++){const c=clean(s.clauses[i]);tick(c.length+1);if(taut(c))continue;if(c.length<=2){B.push(c);if(c.length){const a=c[0],b=c.at(-1);for(const [u,v] of [[-a,b],[-b,a]]){if(!G.has(u))G.set(u,[]);G.get(u).push({v,source:i});tick();}}}else{T.push(c);for(const l of c)I.add(Math.abs(l));}}
 const r=binary({n:s.n,clauses:B},{cap:cap-work});work+=r.work;
 if(r.status==="UNSAT")return {status:"UNSAT",work,binary:r};
 if(r.status!=="SAT")return {status:"UNKNOWN",work};
 const variables=[...I].sort((a,b)=>a-b),idx=new Map(variables.map((v,i)=>[v,i+1]));
 const tr=l=>Math.sign(l)*idx.get(Math.abs(l));
 for(const v of variables)for(const a of [-v,v]){
 const Q=[a],prev=new Map([[a,null]]);for(let j=0;j<Q.length;j++){tick();const u=Q[j];visited++;for(const e of G.get(u)||[]){tick();if(!prev.has(e.v)){prev.set(e.v,{from:u,to:e.v,source:e.source});Q.push(e.v);}}}
 for(const b of Q){tick();if(b===a||!I.has(Math.abs(b)))continue;const clause=clean([-a,b].map(tr)),key=JSON.stringify(clause);if(known.has(key)||taut(clause))continue;known.add(key);const p=[];for(let x=b;x!==a;){tick();const e=prev.get(x);p.push(e);x=e.from;}receipts.push({clause,path:p.reverse()});}
 }
 return {status:"GROUND",work,visited,variables,receipts,source:{n:variables.length,clauses:receipts.map(x=>x.clause).concat(T.map(c=>clean(c.map(tr))))}};
 }catch(e){if(e.message!=="work")throw e;return {status:"UNKNOWN",work};}
}
function verifyGround(s,g){
 const clean=c=>[...new Set(c)].sort((a,b)=>a-b),taut=c=>c.some(l=>c.includes(-l)),same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 try{
 const B=s.clauses.map(clean).filter(c=>!taut(c)&&c.length<=2),T=s.clauses.map(clean).filter(c=>!taut(c)&&c.length===3);
 if(g.status==="UNSAT")return verifyBinary({n:s.n,clauses:B},g.binary);
 if(g.status!=="GROUND"||!Array.isArray(g.variables)||!Array.isArray(g.receipts))return false;
 const V=[...new Set(T.flatMap(c=>c.map(Math.abs)))].sort((a,b)=>a-b);if(!same(V,g.variables))return false;
 const tr=l=>Math.sign(l)*(V.indexOf(Math.abs(l))+1);
 const K=new Set();
 for(const e of g.receipts){if(!Array.isArray(e.path)||!e.path.length)return false;const a=e.path[0].from;let u=a;if(!V.includes(Math.abs(a)))return false;for(const p of e.path){if(p.from!==u||!Number.isInteger(p.source)||p.source<0||p.source>=s.clauses.length||!same(clean(s.clauses[p.source]),clean([-p.from,p.to])))return false;u=p.to;}if(!V.includes(Math.abs(u))||a===u||!same(e.clause,clean([-a,u].map(tr)))||K.has(JSON.stringify(e.clause)))return false;K.add(JSON.stringify(e.clause));}
 return g.source.n===V.length&&same(g.source.clauses,g.receipts.map(x=>x.clause).concat(T.map(c=>clean(c.map(tr)))));
 }catch{return false;}
}
function search(s,{cap=3000000,maxNodes=63}={}){
 if(!Number.isSafeInteger(cap)||cap<0||!Number.isInteger(maxNodes)||maxNodes<1||maxNodes>1023)throw Error("options");
 let work=0,nodes=0,maxDepth=0,branches=0;
 const tick=(k=1)=>{if(work+k>cap)throw Error("work");work+=k;};
 function run(F,depth){
 if(nodes>=maxNodes)return {status:"UNKNOWN"};nodes++;maxDepth=Math.max(maxDepth,depth);
 const B=[];for(const c of F.clauses){tick(c.length+1);if(c.length<=2)B.push(c);}
 const r=binary({n:F.n,clauses:B},{cap:cap-work});work+=r.work;
 if(r.status==="UNSAT")return {status:"UNSAT",certificate:{kind:"binary",proof:r}};
 if(r.status!=="SAT")return {status:"UNKNOWN"};
 const unsat=F.clauses.filter(c=>{tick(c.length+1);return !c.some(l=>r.witness[Math.abs(l)-1]===Number(l>0));});
 if(!unsat.length)return {status:"SAT",witness:r.witness};
 const C=unsat[0],scores=new Map();for(const c of F.clauses){tick(c.length+1);for(const l of c)scores.set(Math.abs(l),(scores.get(Math.abs(l))||0)+1);}
 const l=C.slice().sort((a,b)=>scores.get(Math.abs(b))-scores.get(Math.abs(a))||Math.abs(a)-Math.abs(b))[0],v=Math.abs(l);branches++;
 // Restrict by a unit assignment, remove satisfied clauses, shorten the rest, keep unit to bind witness.
 const restrict=b=>{const t=b?v:-v,clauses=[[t]];for(const c of F.clauses){tick(c.length+1);if(!c.includes(t))clauses.push(c.filter(x=>x!==-t));}return {n:F.n,clauses};};
 const a=Number(l>0),left=run(restrict(a),depth+1);if(left.status==="SAT")return left;
 const right=run(restrict(1-a),depth+1);if(right.status==="SAT")return right;
 if(left.status==="UNSAT"&&right.status==="UNSAT")return {status:"UNSAT",certificate:{kind:"split",v,b:a,left:left.certificate,right:right.certificate}};
 return {status:"UNKNOWN"};
 }
 try{return {...run({n:s.n,clauses:s.clauses.map(c=>[...new Set(c)]).filter(c=>!c.some(l=>c.includes(-l)))},0),work,nodes,maxDepth,branches};}catch(e){if(e.message!=="work")throw e;return {status:"UNKNOWN",work,nodes,maxDepth,branches};}
}
function verifySearch(s,r){
 if(r.status==="SAT")return verifyBinary(s,r);
 if(r.status!=="UNSAT")return false;let nodes=0;
 function check(F,p){
 if(!p||++nodes>1023)return false;if(p.kind==="binary")return p.proof.status==="UNSAT"&&verifyBinary({n:F.n,clauses:F.clauses.filter(c=>c.length<=2)},p.proof);
 if(p.kind!=="split"||!Number.isInteger(p.v)||p.v<1||p.v>F.n||![0,1].includes(p.b))return false;
 const restrict=b=>{const t=b?p.v:-p.v;return {n:F.n,clauses:[[t],...F.clauses.filter(c=>!c.includes(t)).map(c=>c.filter(l=>l!==-t))]};};
 return check(restrict(p.b),p.left)&&check(restrict(1-p.b),p.right);
 }
 try{return check({n:s.n,clauses:s.clauses.map(c=>[...new Set(c)]).filter(c=>!c.some(l=>c.includes(-l)))},r.certificate);}catch{return false;}
}
function solveInterface(s,{cap=3000000,maxNodes=63}={}){
 const g=interfaceGround(s,{cap});let work=g.work;
 if(g.status==="UNKNOWN")return {status:"UNKNOWN",work,g};
 if(!verifyGround(s,g))throw Error("ground");
 if(g.status==="UNSAT")return {status:"UNSAT",work,g};
 const r=search(g.source,{cap:cap-work,maxNodes});work+=r.work;
 if(r.status==="UNKNOWN")return {status:"UNKNOWN",work,g,r};
 if(!verifySearch(g.source,r))throw Error("search");
 if(r.status==="UNSAT")return {status:"UNSAT",work,g,r};
 const B=s.clauses.filter(c=>new Set(c).size<=2).concat(g.variables.map((v,i)=>[r.witness[i]?v:-v]));
 const a=binary({n:s.n,clauses:B},{cap:cap-work});work+=a.work;
 if(a.status==="SAT"&&verifyBinary(s,a))return {status:"SAT",work,g,r,witness:a.witness};
 return {status:"UNKNOWN",work,g,r};
}
function verifyInterface(s,r){if(r.status==="SAT")return verifyBinary(s,r);if(r.status!=="UNSAT"||!verifyGround(s,r.g))return false;return r.g.status==="UNSAT"||r.g.status==="GROUND"&&r.r?.status==="UNSAT"&&verifySearch(r.g.source,r.r);}
module.exports={interfaceGround,verifyGround,search,verifySearch,solveInterface,verifyInterface};
