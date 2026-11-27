"use strict";
const {verifyContinuation}=require("./continuation.js");
function supportLedger(s,r){
 if(r.status!=="UNSAT"||!verifyContinuation(s,r))return null;
 const union=sets=>new Set(sets.flatMap(a=>[...a])),sort=S=>[...S].sort((a,b)=>a-b);
 let current=s,provenance=s.clauses.map((_,i)=>new Set([i])),stages=[];
 function finish(kind,deficit,supports){
  const counts=new Map();let congestion=0;
  for(const S of supports){if(!S.size)throw Error("empty support");for(const i of S){const k=(counts.get(i)||0)+1;counts.set(i,k);congestion=Math.max(congestion,k);}}
  return {kind,deficit,congestion,lowerEnergy:Math.ceil(deficit/congestion),sourceSupport:counts.size,obligations:supports.map(sort),stages};
 }
 for(const q of r.prior.history){
  const rows=q.rows.map(x=>union(x.source.map(i=>provenance[i])));
  if(q.status==="UNSAT"){stages.push({kind:"affine-contradiction",clauses:current.clauses.length});return finish("affine",1,[union(q.contradiction.map(i=>rows[i]))]);}
  const rel=new Map(q.relations.map(x=>[x.v,union(x.rows.map(i=>rows[i]))]));
  provenance=q.sourceIds.map(i=>union([provenance[i],...current.clauses[i].map(l=>rel.get(Math.abs(l))||new Set())]));
  stages.push({kind:"affine-map",clauses:q.source.clauses.length,largest:Math.max(0,...provenance.map(x=>x.size))});current=q.source;
 }
 let terminal;
 if(r.terminal==="prior")terminal=r.prior.routes.at(-1).result;
 else {
  const d=r.attempts[0].reduction,clean=c=>[...new Set(c)].sort((a,b)=>a-b),taut=c=>c.some(l=>c.includes(-l));
  let F=current.clauses.map((c,i)=>({c:clean(c),S:provenance[i]})).filter(x=>!taut(x.c));
  for(const {kind,v,b} of d.trace){
   const P=F.filter(x=>x.c.includes(v)),N=F.filter(x=>x.c.includes(-v)),R=F.filter(x=>!x.c.includes(v)&&!x.c.includes(-v));
   if(kind==="project"){for(const a of P)for(const b of N){const c=clean(a.c.filter(l=>l!==v).concat(b.c.filter(l=>l!==-v)));if(!taut(c))R.push({c,S:union([a.S,b.S])});}}
   else if(kind==="unit"){const yes=b?P:N,no=b?N:P,U=yes.find(x=>x.c.length===1);for(const x of no)R.push({c:x.c.filter(l=>l!==(b?-v:v)),S:union([x.S,U.S])});}
   else if(kind!=="pure")throw Error("kind");
   F=R;
  }
  stages.push({kind:"existential-projection",clauses:F.length,largest:Math.max(0,...F.map(x=>x.S.size))});
  if(d.status==="UNSAT"){const x=F.find(x=>!x.c.length);return finish("empty",1,[x.S]);}
  // Reconcile by exact normalized clause multiset, not producer clause ordering.
  const table=new Map();
  for(const x of F){const k=JSON.stringify(x.c);if(!table.has(k))table.set(k,[]);table.get(k).push(x.S);}
  provenance=d.source.clauses.map(c=>{const a=table.get(JSON.stringify(c));if(!a?.length)throw Error("clause alignment");return a.shift();});
  current=d.source;terminal=r.attempts[0].role;
 }
 if(terminal.certificate.kind==="empty")return finish("empty",1,[provenance[terminal.certificate.source]]);
 const {nodes,demands,classes,pairProofs}=terminal.certificate;
 const S=[];for(const node of nodes)S.push(Number.isInteger(node.source)?provenance[node.source]:union(node.parents.map(i=>S[i])));
 const supports=demands.map(i=>S[i]);for(const e of pairProofs){supports.push(e.proof.kind==="binary"?provenance[e.proof.source]:union(e.proof.ids.map(i=>provenance[i])));}
 return finish("Hall",demands.length-classes.length,supports);
}
function verifyLedger(s,r,e){try{const q=supportLedger(s,r);return !!q&&JSON.stringify(q)===JSON.stringify(e);}catch{return false;}}
module.exports={supportLedger,verifyLedger};
