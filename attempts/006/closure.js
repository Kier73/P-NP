"use strict";
function closure(s,{degree=4,cap=3000000}={}){
 if(!Number.isSafeInteger(s.n)||s.n<0||!Array.isArray(s.clauses)||s.clauses.some(c=>!Array.isArray(c)||c.length>3||c.some(l=>!Number.isSafeInteger(l)||!l||Math.abs(l)>s.n)))throw Error("source");
 if(!Number.isInteger(degree)||degree<1||degree>7||!Number.isSafeInteger(cap)||cap<0)throw Error("options");
 let work=0,generated=0,xors=0,rank=0,peak=0;const basis=new Map(),proof=[],queue=[];
 const tick=(k=1)=>{if(work+k>cap)throw Error("work");work+=k;};
 const bit=v=>1n<<BigInt(v),degreeOf=x=>{let d=0;while(x){x&=x-1n;d++;}return d;};
 const cmp=(a,b)=>a.d-b.d||(a.m<b.m?-1:a.m>b.m?1:0);
 const row=(terms)=>[...terms].map(m=>({m,d:degreeOf(m)})).sort(cmp);
 const xor=(a,b)=>{tick(a.length+b.length+1);let i=0,j=0,out=[];while(i<a.length||j<b.length){if(i===a.length){out.push(b[j++]);continue;}if(j===b.length){out.push(a[i++]);continue;}let c=cmp(a[i],b[j]);if(c===0){i++;j++;}else if(c<0)out.push(a[i++]);else out.push(b[j++]);}xors++;return out;};
 function insert(p,source,mul,parent=null){
  generated++;let deps=[];peak=Math.max(peak,p.length);
  while(p.length){tick();let key=p.at(-1).m,old=basis.get(key);if(!old){const id=proof.length;proof.push({source,mul:mul.toString(),deps,parent});basis.set(key,{p,id});rank++;if(p.at(-1).d<degree)queue.push({p,id});return key===0n?id:null;}deps.push(old.id);p=xor(p,old.p);peak=Math.max(peak,p.length);}
  return null;
 }
 const out=(status,certificate=null)=>({status,degree,certificate,metrics:{work,generated,xors,rank,peak}});
 try{
 const C=[];for(let id=0;id<s.clauses.length;id++){const c=[...new Set(s.clauses[id])];tick(c.length+1);if(c.some(l=>c.includes(-l))||c.length>degree)continue;let terms=new Set([0n]);for(const l of c){let next=new Set(),b=bit(Math.abs(l)-1);for(const t of terms){tick();for(const z of l>0?[t,t|b]:[t|b]){if(next.has(z))next.delete(z);else next.add(z);}}terms=next;}C.push({id,c,terms:[...terms],scope:new Set(c.map(l=>Math.abs(l)-1))});}
 // Order by multiplication degree first. Every row vanishes on all satisfying Boolean assignments.
 for(let k=0;k<=degree;k++)for(const c of C){
  if(c.c.length+k>degree)continue;
  function visit(start,left,mul){
   if(left===0){tick(c.terms.length+1);const p=row(c.terms.map(t=>t|mul));return insert(p,c.id,mul);}
   for(let v=start;v<=s.n-left;v++){tick();if(c.scope.has(v))continue;const id=visit(v+1,left-1,mul|bit(v));if(id!==null)return id;}return null;
  }
  const id=visit(0,k,0n);if(id!==null)return out("UNSAT",{root:id,proof});
 }
 // Amplify newly derived lower-degree identities; basis only grows and each queued row is processed once.
 for(let q=0;q<queue.length;q++){const {p,id}=queue[q];for(let v=0;v<s.n;v++){tick(p.length+1);const mul=bit(v),terms=new Set();for(const t of p){const z=t.m|mul;if(terms.has(z))terms.delete(z);else terms.add(z);}const next=insert(row(terms),null,mul,id);if(next!==null)return out("UNSAT",{root:next,proof});}}
 return out("UNKNOWN");
 }catch(e){if(e.message!=="work")throw e;return out("UNKNOWN");}
}
function verifyClosure(s,r,{cap=30000000}={}){
 if(r.status!=="UNSAT"||!r.certificate||!Array.isArray(r.certificate.proof)||r.certificate.root!==r.certificate.proof.length-1||!Number.isInteger(r.degree)||r.degree<1||r.degree>7)return false;
 const rows=[];let work=0;const tick=k=>{work+=k;if(work>cap)throw Error("work");};
 const toggle=(set,k)=>{if(set.has(k))set.delete(k);else set.add(k);};
 function pop(x){let n=0;while(x){x&=x-1n;n++;}return n;}
 try{
 for(const p of r.certificate.proof){
 if(typeof p.mul!=="string"||!Array.isArray(p.deps))return false;
 const mul=BigInt(p.mul);if(mul<0n||mul>>BigInt(s.n))return false;
 let P=new Set();
 if(p.parent!==null){if(p.source!==null||!Number.isInteger(p.parent)||p.parent<0||p.parent>=rows.length||pop(mul)!==1||[...rows[p.parent]].some(t=>pop(t)>=r.degree))return false;for(const t of rows[p.parent]){tick(1);toggle(P,t|mul);}}
 else{
 if(!Number.isInteger(p.source)||p.source<0||p.source>=s.clauses.length)return false;
 const c=[...new Set(s.clauses[p.source])];if(c.some(l=>c.includes(-l))||c.length+pop(mul)>r.degree||c.some(l=>mul&(1n<<BigInt(Math.abs(l)-1))))return false;
 P=new Set([mul]);for(const l of c){const next=new Set(),b=1n<<BigInt(Math.abs(l)-1);for(const t of P){tick(1);if(l>0)toggle(next,t);toggle(next,t|b);}P=next;}
 }
 for(const j of p.deps){if(!Number.isInteger(j)||j<0||j>=rows.length)return false;for(const t of rows[j]){tick(1);toggle(P,t);}}
 if(!P.size||[...P].some(t=>pop(t)>r.degree))return false;rows.push(P);
 }
 const end=rows.at(-1);return end?.size===1&&end.has(0n);
 }catch{return false;}
}

module.exports={closure,verifyClosure};
