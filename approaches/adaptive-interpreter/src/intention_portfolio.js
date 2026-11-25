// SG-033: intention-specific witness potential and indexed contradiction admission under a shared envelope.
function makePortfolio(C,M,D,P,W){
"use strict";
const valid=s=>s?.kind==="cnf"&&Number.isInteger(s.n)&&s.n>=1&&s.n<=4096&&Array.isArray(s.clauses)&&s.clauses.length<=50000&&s.clauses.every(c=>Array.isArray(c)&&c.length<=3&&c.every(l=>Number.isInteger(l)&&l!==0&&Math.abs(l)<=s.n));
const bind=s=>JSON.stringify({kind:s.kind,n:s.n,clauses:s.clauses}),length=s=>1+s.n+s.clauses.reduce((a,c)=>a+c.length+1,0),cap=s=>Math.min(20000000,16*length(s)**2,3000000);
const holds=(s,w)=>Array.isArray(w)&&w.length===s.n&&w.every(b=>b===0||b===1)&&s.clauses.every(c=>c.some(l=>w[Math.abs(l)-1]===Number(l>0)));
function repair(s,work,seed=33033){
 if(!valid(s)||!Number.isSafeInteger(work)||work<0||work>cap(s)||!Number.isInteger(seed)||seed<0||seed>4294967295)throw Error("repair options");
 let used=0,flips=0,restarts=0,best=null,bestEnergy=Infinity,energy=null;const tick=(k=1)=>{if(used+k>work)throw Error("work");used+=k;},rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n;};
 const stats=()=>({work:used,flips,restarts,bestEnergy:Number.isFinite(bestEnergy)?bestEnergy:null});
 try{
  const clauses=[],occ=Array.from({length:s.n+1},()=>[]);tick(s.n+1);
  for(const c0 of s.clauses){tick(c0.length+1);const c=[...new Set(c0)];if(c.some(l=>c.includes(-l)))continue;if(!c.length)return {status:"UNKNOWN",reason:"empty-clause",phase:null,metrics:stats()};const i=clauses.length;clauses.push(c);for(const l of c){tick();occ[Math.abs(l)].push({i,l});}}
  let w=[],counts=[],bad=[],index=[];
  const insert=i=>{index[i]=bad.length;bad.push(i);},remove=i=>{const j=index[i],last=bad.pop();if(j<bad.length){bad[j]=last;index[last]=j;}index[i]=-1;};
  function remember(){if(bad.length<bestEnergy){tick(s.n);bestEnergy=bad.length;best=w.slice();}}
  function restart(){tick(s.n);w=Array.from({length:s.n},()=>rnd(2));counts=[];bad=[];index=[];for(let i=0;i<clauses.length;i++){const c=clauses[i];tick(c.length+1);let z=c.reduce((a,l)=>a+Number(w[Math.abs(l)-1]===Number(l>0)),0);counts.push(z);index.push(-1);if(!z)insert(i);}restarts++;remember();}
  restart();let epoch=0;
  while(bad.length){
   if(epoch>=Math.max(16,8*s.n)){restart();epoch=0;continue;}
   const c=clauses[bad[rnd(bad.length)]],cand=[];
   // Exact potential difference: only incident clauses can change.
   for(const l of c){const v=Math.abs(l);let delta=0;for(const e of occ[v]){tick();const truth=w[v-1]===Number(e.l>0);if(truth&&counts[e.i]===1)delta++;else if(!truth&&counts[e.i]===0)delta--;}cand.push({v,delta});}
   const min=Math.min(...cand.map(x=>x.delta)),eligible=cand.filter(x=>x.delta===min);
   const chosen=rnd(5)===0?cand[rnd(cand.length)]:eligible[rnd(eligible.length)],v=chosen.v;
   // Complete a flip only if its charge fits. No partially updated state.
   tick(occ[v].length+1);for(const e of occ[v]){const i=e.i,truth=w[v-1]===Number(e.l>0),old=counts[i];counts[i]+=truth?-1:1;if(old===0&&counts[i]>0)remove(i);else if(old>0&&counts[i]===0)insert(i);}w[v-1]^=1;flips++;epoch++;
   remember();
  }
  return {status:"SAT",witness:w.slice(),phase:w.slice(),metrics:stats()};
 }catch(e){if(e.message==="work")return {status:"UNKNOWN",reason:"repair-cap",phase:best,metrics:stats()};throw e;}
}
function orient(s){
 const count=Array(s.n).fill(0);
 for(const c of s.clauses)for(const l of c)count[Math.abs(l)-1]+=Math.sign(l);
 return count.map(x=>x>0?-1:1);
}
function transport(s,signs){return {kind:"cnf",n:s.n,clauses:s.clauses.map(c=>c.map(l=>l*signs[Math.abs(l)-1]))};}
function verify(s,r,work=cap(s),audit={}){
 audit.work=0;try{
  if(!valid(s)||!Number.isSafeInteger(work)||work<0||work>cap(s)||r?.source!==bind(s))return false;
  if(r.status==="SAT"){const cost=length(s)-1;if(cost>work)return false;audit.work=cost;return holds(s,r.witness);}
  if(r.status==="UNSAT"&&r.method==="hall"){
   const q=r.hall;if(q?.method!=="hall-resolution"||q.decision!=="UNSAT"||q.status!=="proposal")return false;
   if(r.signs===undefined)return P.verify(s,"decision",{...q,status:"exact"},work,audit);
   if(!Array.isArray(r.signs)||r.signs.length!==s.n||!r.signs.every(b=>b===1||b===-1)||length(s)-1>work)return false;
   const t=transport(s,r.signs),a={work:0},ok=P.verify(t,"decision",{...q,status:"exact"},work-(length(s)-1),a);audit.work=length(s)-1+a.work;return ok;
  }
  if(r.status!=="UNSAT"||!Array.isArray(r.learned)||!r.learned.length||r.learned.at(-1).length!==0)return false;
  return r.proofPolicy==="watched"?W.check(s,r.learned,work,audit):r.proofPolicy==="demand"?D.check(s,r.learned,work,audit):M.verifyLedger(s,{source:bind(s),revision:0,clauses:r.learned},work,audit);
 }catch{return false;}
}
function run(s,{work=cap(s),policy="composed",seed=33033,proofPolicy=policy==="composed"?"watched":"indexed"}={}){
 if(!valid(s)||!Number.isSafeInteger(work)||work<0||work>cap(s)||!["conflict","repair","hybrid","phase","short","hall","signed-hall","composed"].includes(policy)||!["indexed","demand","watched"].includes(proofPolicy)||!Number.isInteger(seed)||seed<0||seed>4294967295)throw Error("options");
 let used=0,attempts=[];const reserve=Math.min(work,length(s)-1);
 function finish(status,body,method){
  const r={source:bind(s),status,...body,method,proofPolicy},a={};let ok=verify(s,r,work-used,a);used+=a.work??0;
  return {status:ok?status:"UNKNOWN",...(ok?r:{reason:"verification-cap"}),metrics:{work:used,cap:work,attempts,verification:a.work??0,...(proofPolicy==="indexed"?{}:{proofAudit:a})}};
 }
 let phase=null;
 if(policy==="hall"||policy==="signed-hall"||policy==="composed"){
  const allowance=Math.min(Math.max(0,work-reserve),policy==="hall"||policy==="signed-hall"?work:Math.max(Math.floor(work/32),32*length(s)));
  const translation=policy!=="hall"?2*(length(s)-1):0;
  let signs=null,t=s,r={status:"UNKNOWN",reason:"translation-cap",work:0};
  if(allowance>=translation){if(policy!=="hall"){signs=orient(s);t=transport(s,signs);used+=translation;}r=P.proposeHall(t,{work:allowance-translation});used+=r.work;}
  attempts.push({method:"hall",status:r.status,decision:r.decision??null,work:r.work,translation:signs?translation:0});
  if(r.status==="proposal"){
   if(r.decision==="SAT"){const w=BigInt(r.proof.witness);return finish("SAT",{witness:Array.from({length:s.n},(_,i)=>Number((w>>BigInt(i))&1n)^Number(signs?.[i]===-1))},"hall");}
   return finish("UNSAT",{hall:r,...(signs?{signs}:{})},"hall");
  }
  if(policy==="hall"||policy==="signed-hall")return {status:"UNKNOWN",reason:r.reason,metrics:{work:used,cap:work,attempts}};
 }
 if(policy!=="conflict"){
  const allowance=policy==="repair"?Math.max(0,work-reserve):Math.min(Math.max(0,work-used-reserve),Math.floor(work/(policy==="short"||policy==="composed"?64:8)));
  const q=repair(s,allowance,seed);used+=q.metrics.work;attempts.push({method:"repair",status:q.status,...q.metrics});phase=q.phase;
  if(q.status==="SAT"&&policy!=="phase")return finish("SAT",{witness:q.witness},"repair");
  if(policy==="repair")return {status:"UNKNOWN",reason:q.reason,metrics:{work:used,cap:work,attempts}};
 }
 const room=Math.max(0,work-used-reserve);
 // Phase setting is charged by the proposal backend. Its budget is
 // checked before invocation to avoid an initialization exception.
 if(room<s.n&&phase!==null)return {status:"UNKNOWN",reason:"phase-cap",metrics:{work:used,cap:work,attempts}};
 const r=C.propose(s,{work:room,initialPhase:phase});used+=r.metrics.work;
 attempts.push({method:"conflict",status:r.status,decision:r.decision??null,...r.metrics});
 if(r.status==="proposal")return finish(r.decision,r.decision==="SAT"?{witness:r.witness}:{learned:r.learned},"conflict-indexed");
 return {status:"UNKNOWN",reason:r.reason,metrics:{work:used,cap:work,attempts}};
}
return {run,verify,repair,length,cap};
}
module.exports=makePortfolio(require('./conflict_ground.js'),require('./ground_memory.js'),require('./demand_refutation.js'),require('./portfolio.js'),require('./watched_refutation.js'));
