// SG-035: source-relative flip algebra and independently qualified Hamming radius exclusions.
function makeRadius(H,P){
"use strict";
const bind=s=>JSON.stringify({kind:s.kind,n:s.n,clauses:s.clauses});
const valid=s=>s?.kind==="cnf"&&Number.isInteger(s.n)&&s.n>=1&&s.n<=4096&&Array.isArray(s.clauses)&&s.clauses.length<=50000&&s.clauses.every(c=>Array.isArray(c)&&c.length<=3&&c.every(l=>Number.isInteger(l)&&l!==0&&Math.abs(l)<=s.n));
const centerOK=(s,a)=>Array.isArray(a)&&a.length===s.n&&a.every(x=>x===0||x===1);
const radiusOK=(s,k)=>Number.isInteger(k)&&k>=0&&k<=Math.min(s.n,32);
const normalized=c=>[...new Set(c)];
const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
function meter(cap){return {work:0,tick(k=1){if(this.work+k>cap)throw Error("work");this.work+=k;}}}
function verify(s,r,work=P.cap(s),audit={}){
 const M=meter(work);let nodes=0;try{
 if(!valid(s)||!Number.isSafeInteger(work)||work<0||work>P.cap(s)||r?.source!==bind(s)||!centerOK(s,r.center)||!radiusOK(s,r.radius))return false;
 const a=r.center,w=r.witness;
 if(r.status==="SAT"){M.tick(s.n);if(!centerOK(s,w)||w.reduce((z,x,i)=>z+Number(x!==a[i]),0)>r.radius)return false;for(const c of s.clauses){M.tick(c.length+1);if(!c.some(l=>w[Math.abs(l)-1]===Number(l>0)))return false;}return true;}
 if(r.status!=="EXCLUDED"||r.lower!==r.radius+1)return false;
 const chosen=new Set();
 function positive(id){M.tick();if(!Number.isInteger(id)||id<0||id>=s.clauses.length)throw Error("clause");let c=normalized(s.clauses[id]),V=[];for(const l of c){M.tick();let v=Math.abs(l);const old=a[v-1]===Number(l>0);if(old!==chosen.has(v))throw Error("not violated");if(!old)V.push(v);}return V.sort((x,y)=>x-y);}
 function visit(t){
  M.tick();nodes++;if(!t||typeof t!=="object")return false;
  if(t.kind==="packing"){
   if(!Array.isArray(t.clauses)||!t.clauses.length||t.clauses.length>s.clauses.length)return false;
   const V=new Set();for(const id of t.clauses){const pos=positive(id);if(!pos.length)return false;for(const v of pos){if(V.has(v))return false;V.add(v);}}
   return t.clauses.length>r.radius-chosen.size;
  }
  const V=positive(t.clause);
  if(t.kind==="closed")return V.length===0||chosen.size===r.radius;
  if(t.kind!=="branch"||!V.length||chosen.size>=r.radius||!Array.isArray(t.children)||t.children.length!==V.length)return false;
  for(let i=0;i<V.length;i++){const b=t.children[i];if(b?.v!==V[i]||chosen.has(b.v))return false;chosen.add(b.v);const yes=visit(b.proof);chosen.delete(b.v);if(!yes)return false;}return true;
 }
 return visit(r.proof);
 }catch{return false;}finally{audit.work=M.work;audit.nodes=nodes;}
}
function run(s,a,k,{work=P.cap(s)}={}){
 if(!valid(s)||!centerOK(s,a)||!radiusOK(s,k)||!Number.isSafeInteger(work)||work<0||work>P.cap(s))throw Error("options");
 const M=meter(work),C=[],O=Array.from({length:s.n+1},()=>[]),counts=[],bad=new Set(),chosen=new Set();let nodes=0,packed=0,forced=0,branches=0,deepest=0;
 const metrics=()=>({work:M.work,nodes,packed,forced,branches,deepest});
 function flip(v){M.tick(O[v].length+1);for(const [i,positive] of O[v]){const old=counts[i];counts[i]+=positive?(chosen.has(v)?-1:1):(chosen.has(v)?1:-1);if(old===0&&counts[i]>0)bad.delete(i);else if(old>0&&counts[i]===0)bad.add(i);}if(chosen.has(v))chosen.delete(v);else chosen.add(v);}
 try{
  M.tick(s.n);
  for(let id=0;id<s.clauses.length;id++){const raw=s.clauses[id];M.tick(raw.length+1);const c=normalized(raw);if(c.some(l=>c.includes(-l)))continue;const i=C.length,pos=[];let z=0;for(const l of c){let v=Math.abs(l),old=a[v-1]===Number(l>0);M.tick();O[v].push([i,!old]);if(old)z++;else pos.push(v);}C.push({id,pos:pos.sort((x,y)=>x-y)});counts.push(z);if(!z)bad.add(i);}
  function search(){
   M.tick();nodes++;deepest=Math.max(deepest,chosen.size);
   if(!bad.size){M.tick(s.n);return {witness:a.map((b,i)=>b^Number(chosen.has(i+1)))};}
   let best=null,pack=[],seen=new Set();
   // Every currently violated clause must gain one of its initially false
   // literals. Pairwise disjoint positive supports give a certified lower bound.
   for(const i of bad){M.tick();const q=C[i],V=q.pos;
    if(!V.length||chosen.size===k)return {proof:{kind:"closed",clause:q.id}};
    if(best===null||V.length<best.pos.length||V.length===best.pos.length&&q.id<best.id)best=q;
    M.tick(V.length);if(V.every(v=>!seen.has(v))){pack.push(q.id);for(const v of V)seen.add(v);if(pack.length>k-chosen.size){packed++;return {proof:{kind:"packing",clauses:pack}};}}
   }
   if(best.pos.length===1)forced++;else branches++;
   const children=[];
   for(const v of best.pos){flip(v);const t=search();if(t.witness)return t;flip(v);children.push({v,proof:t.proof});}
   return {proof:{kind:"branch",clause:best.id,children}};
  }
  const t=search(),r={source:bind(s),center:a.slice(),radius:k,...(t.witness?{status:"SAT",witness:t.witness}:{status:"EXCLUDED",lower:k+1,proof:t.proof})},audit={};
  if(!verify(s,r,work-M.work,audit))return {status:"UNKNOWN",reason:"verification-cap",metrics:{...metrics(),verification:audit.work,total:M.work+audit.work}};
  return {...r,metrics:{...metrics(),verification:audit.work,total:M.work+audit.work}};
 }catch(e){if(e.message==="work")return {status:"UNKNOWN",reason:"work",metrics:{...metrics(),total:M.work}};throw e;}
}
function inspect(s,{work=P.cap(s),radius=Math.min(s.n,Math.floor(Math.log2(P.length(s)))),seed=33033}={}){
 if(!valid(s)||!radiusOK(s,radius)||!Number.isSafeInteger(work)||work<0||work>P.cap(s))throw Error("options");
 const r=H.repair(s,Math.floor(work/4),seed),left=work-r.metrics.work;
 if(!r.phase)return {status:"UNKNOWN",reason:"no-center",repair:r.metrics,total:r.metrics.work};
 const q=run(s,r.phase,radius,{work:left});
 return {...q,repair:r.metrics,total:r.metrics.work+q.metrics.total};
}
// Transport a qualified exclusion to an original-coordinate
// pseudo-Boolean consequence. Never treat it as global UNSAT.
function inequality(s,r,work=P.cap(s)){
 if(!valid(s)||r?.status!=="EXCLUDED"||!Number.isSafeInteger(work)||work<s.n||work>P.cap(s))return {status:"UNKNOWN",reason:"contract"};
 const audit={};if(!verify(s,r,work-s.n,audit))return {status:"UNKNOWN",reason:"qualification",work:audit.work};
 let ones=0;const coefficients=r.center.map(b=>{ones+=b;return 1-2*b;});
 return {status:"consequence",source:bind(s),coefficients,rhs:r.lower-ones,sense:">=",radius:r.radius,work:audit.work+s.n};
}
return {run,verify,inspect,inequality};
}
module.exports=makeRadius(require('./residual_potential.js'),require('./intention_portfolio.js'));
