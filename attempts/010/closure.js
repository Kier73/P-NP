"use strict";
const {binary,verifyBinary}=require("../009/binary.js");
function closure(s,{cap=3000000,rounds=2,pairs=true}={}){
 if(!Number.isSafeInteger(cap)||cap<0||!Number.isInteger(rounds)||rounds<1||rounds>8)throw Error("options");
 let work=0,probes=0,passes=0;const tick=(k=1)=>{if(work+k>cap)throw Error("work");work+=k;};
 const clean=c=>[...new Set(c)].sort((a,b)=>a-b),key=c=>JSON.stringify(clean(c)),C=s.clauses.map(clean),known=new Set(C.map(key)),derived=[];
 const out=(status,extra={})=>({status,work,probes,passes,derived,...extra});
 function probe(assumptions){
  probes++;const a=new Map(assumptions.map(l=>[Math.abs(l),Number(l>0)])),steps=[];
  let changed=true;while(changed){changed=false;for(let i=0;i<C.length;i++){const c=C[i];tick(c.length+1);let sat=false,free=[];for(const l of c){const x=a.get(Math.abs(l));if(x===Number(l>0)){sat=true;break;}if(x===undefined)free.push(l);}if(sat)continue;if(!free.length)return {assumptions,steps,conflict:i};if(free.length===1){const l=free[0];a.set(Math.abs(l),Number(l>0));steps.push({literal:l,source:i});changed=true;}}}
  return null;
 }
 try{
 const V=[...new Set(C.filter(c=>c.length===3).flatMap(c=>c.map(Math.abs)))].sort((a,b)=>a-b),L=V.flatMap(v=>[-v,v]);
 function add(A){const c=clean(A.map(l=>-l)),k=key(c);if(known.has(k))return false;const p=probe(A);if(!p)return false;known.add(k);C.push(c);derived.push({clause:c,...p});return true;}
 for(let k=0;k<rounds;k++){passes++;let changed=false;
  for(const a of L){tick();if(add([a]))changed=true;}
  // Pair acquisition is restricted to the nonlinear interface, never to eliminated coordinates.
  if(pairs)for(let i=0;i<L.length;i++)for(let j=i+1;j<L.length;j++){tick();if(Math.abs(L[i])===Math.abs(L[j])||known.has(key([-L[i]]))||known.has(key([-L[j]])))continue;if(add([L[i],L[j]]))changed=true;}
  const B=C.filter(c=>c.length<=2),r=binary({n:s.n,clauses:B},{cap:cap-work});work+=r.work;
  if(r.status==="UNSAT")return out("UNSAT",{binary:r});
  if(r.status==="SAT"&&verifyBinary(s,r))return out("SAT",{witness:r.witness});
  if(!changed)break;
 }
 return out("UNKNOWN",{source:{n:s.n,clauses:C}});
 }catch(e){if(e.message!=="work")throw e;return out("UNKNOWN");}
}
function verifyClosure(s,r){
 if(r.status==="SAT")return verifyBinary(s,r);
 if(!["UNSAT","UNKNOWN"].includes(r.status)||!Array.isArray(r.derived))return false;
 const clean=c=>[...new Set(c)].sort((a,b)=>a-b),same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),C=s.clauses.map(clean);
 try{for(const d of r.derived){
  if(!Array.isArray(d.assumptions)||d.assumptions.length<1||d.assumptions.length>2||new Set(d.assumptions.map(Math.abs)).size!==d.assumptions.length||d.assumptions.some(l=>!Number.isInteger(l)||!l||Math.abs(l)>s.n)||!same(d.clause,clean(d.assumptions.map(l=>-l)))||!Array.isArray(d.steps))return false;
  const a=new Map(d.assumptions.map(l=>[Math.abs(l),Number(l>0)]));
  const status=c=>{let sat=false,free=[];for(const l of c){const x=a.get(Math.abs(l));if(x===Number(l>0))sat=true;else if(x===undefined)free.push(l);}return {sat,free};};
  for(const e of d.steps){if(!Number.isInteger(e.source)||e.source<0||e.source>=C.length)return false;const q=status(C[e.source]);if(q.sat||q.free.length!==1||q.free[0]!==e.literal)return false;a.set(Math.abs(e.literal),Number(e.literal>0));}
  if(!Number.isInteger(d.conflict)||d.conflict<0||d.conflict>=C.length)return false;const q=status(C[d.conflict]);if(q.sat||q.free.length)return false;C.push(d.clause);
 }
 if(r.status==="UNSAT")return r.binary.status==="UNSAT"&&verifyBinary({n:s.n,clauses:C.filter(c=>c.length<=2)},r.binary);
 return !r.source||r.source.n===s.n&&same(r.source.clauses,C);
 }catch{return false;}
}
module.exports={closure,verifyClosure};
