"use strict";
const {binary,verifyBinary}=require("../009/binary.js");
function anticipate(s,{cap=3000000,rounds=2}={}){
 if(!Number.isSafeInteger(cap)||cap<0||!Number.isInteger(rounds)||rounds<1||rounds>8||!Number.isSafeInteger(s.n)||s.n<0||!Array.isArray(s.clauses)||s.clauses.some(c=>!Array.isArray(c)||c.length>3||c.some(l=>!Number.isSafeInteger(l)||!l||Math.abs(l)>s.n)))throw Error("options/source");
 let work=0,probes=0,passes=0,quiet=0,active=0,binaryConflict=0,nonlinearConflict=0,bypass=0,activation=0,scanned=0,propagations=0;
 const tick=(k=1)=>{if(work+k>cap)throw Error("work");work+=k;},clean=c=>[...new Set(c)].sort((a,b)=>a-b),key=c=>JSON.stringify(clean(c));
 const C=[],known=new Set(),units=[],B=new Map(),T=new Map(),V=new Set(),derived=[];let empty=-1;
 const out=(status,extra={})=>({status,work,probes,passes,derived,metrics:{quiet,active,binaryConflict,nonlinearConflict,bypass,activation,scanned,propagations},...extra});
 function index(c){const i=C.length;C.push(c);known.add(key(c));tick(c.length+1);if(c.some(l=>c.includes(-l)))return;if(!c.length){empty=i;return;}if(c.length===1){units.push(i);return;}const M=c.length===2?B:T;for(const l of c){tick();if(!M.has(l))M.set(l,[]);M.get(l).push(i);if(c.length===3)V.add(Math.abs(l));}}
 function probe(a){
  probes++;const A=new Map([[Math.abs(a),Number(a>0)]]),Q=[a],steps=[],pending=new Set();let q=0,entered=false;
  const conflict=i=>{if(entered)nonlinearConflict++;else binaryConflict++;return {assumptions:[a],steps,conflict:i};};
  function inspect(i){tick(C[i].length+1);scanned++;let free=0,last=0;for(const l of C[i]){const x=A.get(Math.abs(l));if(x===Number(l>0))return -1;if(x===undefined){free++;last=l;}}if(!free)return i;if(free===1){A.set(Math.abs(last),Number(last>0));Q.push(last);steps.push({literal:last,source:i});propagations++;}return -1;}
  if(empty>=0)return conflict(empty);
  for(const i of units){const k=inspect(i);if(k>=0)return conflict(k);}
  while(true){
   // Complete binary reachability first. Save the exact assignment and receipt prefix.
   while(q<Q.length){tick();const l=Q[q++];for(const i of B.get(-l)||[]){tick();const k=inspect(i);if(k>=0)return conflict(k);}for(const i of T.get(-l)||[]){tick();pending.add(i);}}
   // Only clauses touched by a false literal can have become unit or contradictory.
   // At this frontier the actual nonlinear activation predicate is exact.
   let changed=false;
   for(const i of pending){tick(C[i].length+1);scanned++;let sat=false,free=0;for(const l of C[i]){const x=A.get(Math.abs(l));if(x===Number(l>0)){sat=true;break;}if(x===undefined)free++;}
    if(sat||free>1)continue;
    if(!entered){active++;entered=true;}activation++;const old=Q.length,k=inspect(i);if(k>=0)return conflict(k);if(Q.length>old){changed=true;break;}
   }
   if(!changed){if(!entered)quiet++;return null;}
   // Already visited clauses are harmless; recheck only pending touched clauses.
  }
 }
 try{
 for(const c of s.clauses)index(clean(c));
 const L=[...V].sort((a,b)=>a-b).flatMap(v=>[-v,v]);
 for(let k=0;k<rounds;k++){passes++;let changed=false;
  for(const a of L){tick();const c=[-a];if(known.has(key(c)))continue;if(empty<0&&!units.length&&!(B.get(-a)||[]).length){bypass++;continue;}const p=probe(a);if(p){index(c);derived.push({clause:c,...p});changed=true;}}
  const r=binary({n:s.n,clauses:C.filter(c=>c.length<=2)},{cap:cap-work});work+=r.work;
  if(r.status==="UNSAT")return out("UNSAT",{binary:r});
  if(r.status==="SAT"&&verifyBinary(s,r))return out("SAT",{witness:r.witness});
  if(!changed)break;
 }
 return out("UNKNOWN",{source:{n:s.n,clauses:C}});
 }catch(e){if(e.message!=="work")throw e;return out("UNKNOWN");}
}
module.exports={anticipate};
