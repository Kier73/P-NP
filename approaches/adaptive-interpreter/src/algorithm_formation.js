// SG-036: obstruction-selected exact consensus contraction and alternative algorithm compilation.
function makeFormation(P,H,A,G,S,T,D){
"use strict";
const valid=s=>s?.kind==="cnf"&&Number.isInteger(s.n)&&s.n>=1&&s.n<=4096&&Array.isArray(s.clauses)&&s.clauses.length<=50000&&s.clauses.every(c=>Array.isArray(c)&&c.length<=3&&c.every(l=>Number.isInteger(l)&&l&&Math.abs(l)<=s.n));
const bind=s=>JSON.stringify({kind:s.kind,n:s.n,clauses:s.clauses}),canon=c=>[...new Set(c)].sort((a,b)=>a-b),taut=c=>c.some(l=>c.includes(-l)),key=c=>c.join(","),same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
function meter(cap){return{work:0,tick(k=1){if(this.work+k>cap)throw Error("work");this.work+=k;}}}
function initial(s,M){let C=new Map();for(let raw of s.clauses){M.tick(raw.length+1);const c=canon(raw);if(!taut(c))C.set(key(c),c);}return C;}
function verifyTranslation(s,r,work=P.cap(s),audit={}){
 const M=meter(work);try{
 if(!valid(s)||!Number.isSafeInteger(work)||work<0||work>P.cap(s)||r?.source!==bind(s)||!Array.isArray(r.steps)||r.steps.length>s.clauses.length)return false;
 const C=initial(s,M);
 for(const t of r.steps){M.tick();if(!t||typeof t.a!=="string"||typeof t.b!=="string"||!Number.isInteger(t.pivot)||!t.pivot||t.a===t.b)return false;const a=C.get(t.a),b=C.get(t.b);if(!a||!b||!a.includes(t.pivot)||!b.includes(-t.pivot))return false;M.tick(a.length+b.length+1);const d=a.filter(l=>l!==t.pivot);if(!same(d,b.filter(l=>l!==-t.pivot)))return false;C.delete(t.a);C.delete(t.b);C.set(key(d),d);}
 M.tick(C.size);return same({kind:"cnf",n:s.n,clauses:[...C.values()]},r.reduced);
 }catch{return false;}finally{audit.work=M.work;}
}
function contract(s,{work=P.cap(s),focus=[]}={}){
 if(!valid(s)||!Number.isSafeInteger(work)||work<0||work>P.cap(s)||!Array.isArray(focus)||!focus.every(i=>Number.isInteger(i)&&i>=0&&i<s.clauses.length))throw Error("options");
 const M=meter(work),steps=[];try{
 const C=initial(s,M),queue=[];for(const i of focus){M.tick(s.clauses[i].length+1);queue.push(key(canon(s.clauses[i])));}for(const k of C.keys()){M.tick();queue.push(k);}
 for(let j=0;j<queue.length;j++){M.tick();const k=queue[j],c=C.get(k);if(!c)continue;for(const l of c){M.tick(c.length+1);const other=key(canon(c.map(x=>x===l?-l:x)));if(!C.has(other))continue;const d=c.filter(x=>x!==l);steps.push({a:k,b:other,pivot:l});C.delete(k);C.delete(other);const q=key(d);C.set(q,d);queue.push(q);break;}}
 M.tick(C.size);const r={source:bind(s),steps,reduced:{kind:"cnf",n:s.n,clauses:[...C.values()]}},a={};
 if(!verifyTranslation(s,r,work-M.work,a))return {status:"UNKNOWN",reason:"translation-verification",metrics:{work:M.work,verification:a.work,total:M.work+a.work,contractions:steps.length}};
 return {status:"translated",...r,metrics:{work:M.work,verification:a.work,total:M.work+a.work,contractions:steps.length,clauses:r.reduced.clauses.length}};
 }catch(e){if(e.message!=="work")throw e;return {status:"UNKNOWN",reason:"translation-work",metrics:{work:M.work,total:M.work,contractions:steps.length}};}
}
function verify(s,r,work=P.cap(s),audit={}){
 audit.work=0;try{
 if(!valid(s)||!Number.isSafeInteger(work)||work<0||work>P.cap(s)||r?.source!==bind(s))return false;
 if(r.method==="affine-hot-start"){
  if(!["SAT","UNSAT"].includes(r.status)||r.direct?.status!==r.status)return false;
  const a={};const ok=D.verify(s,r.direct,work,a);audit.work=a.work??0;return ok;
 }
 if(r.method==="obstruction-higher-affine"){
  if(!["SAT","UNSAT"].includes(r.status)||r.higher?.status!==r.status)return false;
  const a={};
  const qualified=verifyFailure(s,{source:r.source,status:"UNKNOWN",reason:"language-excluded",translation:r.translation,gate:r.gate},work,a);
  audit.work=a.work??0;if(!qualified)return false;
  const b={};
  const ok=T.verify(s,r.translation.reduced,r.higher,Math.min(P.cap(s),Math.max(0,work-audit.work)),b);
  audit.work+=b.work??0;return ok;
 }
 if(r.method==="obstruction-symbolic-quotient"){
  if(!["SAT","UNSAT"].includes(r.status)||r.symbolic?.status!==r.status)return false;
  const a={};
  const qualified=verifyFailure(s,{source:r.source,status:"UNKNOWN",reason:"language-excluded",translation:r.translation,gate:r.gate},work,a);
  audit.work=a.work??0;if(!qualified)return false;
  const b={};
  const ok=S.verify(s,r.translation.reduced,r.symbolic,Math.min(P.cap(s),Math.max(0,work-audit.work)),b);
  audit.work+=b.work??0;return ok;
 }
 if(r.method==="obstruction-conditional-product"){
  if(!["SAT","UNSAT"].includes(r.status)||r.section?.status!==r.status)return false;
  const a={};
  const qualified=verifyFailure(s,{source:r.source,status:"UNKNOWN",reason:"language-excluded",translation:r.translation,gate:r.gate},work,a);
  audit.work=a.work??0;if(!qualified)return false;
  const b={};
  const ok=G.verify(s,r.translation.reduced,r.section,Math.min(P.cap(s),Math.max(0,work-audit.work)),b);
  audit.work+=b.work??0;return ok;
 }
 if(r.method==="obstruction-portfolio"){
  if(!["SAT","UNSAT"].includes(r.status)||r.fallback?.status!==r.status)return false;
  // Independently qualify the algorithm-space gate and the original decision.
  const a={};
  const qualified=verifyFailure(s,{source:r.source,status:"UNKNOWN",reason:"language-excluded",translation:r.translation,gate:r.gate},work,a);
  audit.work=a.work??0;if(!qualified)return false;
  const b={};const ok=P.verify(s,r.fallback,Math.min(P.cap(s),Math.max(0,work-audit.work)),b);
  audit.work+=b.work??0;return ok;
 }
 if(r.status==="SAT")return A.verify(s,r,work,audit);
 if(r.status!=="UNSAT")return false;
 if(r.method!=="consensus-horn")return A.verify(s,r,work,audit);
 const a={};const ok=verifyTranslation(s,r.translation,work,a);audit.work=a.work;if(!ok)return false;const b={};const yes=r.decision?.status==="UNSAT"&&A.verify(r.translation.reduced,r.decision,Math.min(P.cap(r.translation.reduced),work-a.work),b);audit.work+=b.work??0;return yes;
 }catch{return false;}
}
function run(s,{work=P.cap(s),pilot=true,seed=33033,routeExcluded=true,routePolicy="composed"}={}){
 if(!valid(s)||!Number.isSafeInteger(work)||work<0||work>P.cap(s)||(typeof pilot!=="boolean"||typeof routeExcluded!=="boolean"||!["composed","conditional-product","symbolic-quotient","higher-affine","affine-hot-start"].includes(routePolicy)))throw Error("options");
 let used=0,attempts=[];const source=bind(s),reserve=Math.min(work,P.length(s)-1);
 const remaining=()=>Math.max(0,work-used);
 const unknown=(reason,extra={})=>({source,status:"UNKNOWN",reason,...extra,metrics:{work:used,cap:work,attempts}});
 function sat(witness,method,extra={}){const r={source,status:"SAT",method,witness,...extra},a={};let ok=verify(s,r,remaining(),a);used+=a.work??0;return ok?{...r,metrics:{work:used,cap:work,attempts,verification:a.work}}:unknown("verification-cap");}
 // Source-certified affine observations admit themselves. Requiring an unrelated
 // Horn-language failure first would make a valid Ground pay for an unnecessary
 // language exclusion. Opt-in hot start bypasses that gate entirely.
 if(routePolicy==="affine-hot-start"){
  const q=D.run(s,{work:Math.max(0,remaining()-reserve),seed,maxCandidates:Math.min(24,s.n)});
  used+=q.metrics.work;
  attempts.push({method:"source-qualified-affine",status:q.status,reason:q.reason??null,work:q.metrics.work});
  if(q.status==="SAT"||q.status==="UNSAT")
   return {source,status:q.status,method:"affine-hot-start",direct:q,metrics:{work:used,cap:work,attempts}};
  return unknown(q.reason??"no-admitted-affine-ground",{direct:q});
 }
 if(pilot){
 const q=H.repair(s,Math.min(Math.floor(work/16),Math.max(0,remaining()-reserve)),seed);used+=q.metrics.work;attempts.push({method:"weighted-potential",status:q.status,...q.metrics});
 if(q.status==="SAT")return sat(q.witness,"weighted-potential");
 }
 const a=A.run(s,{work:Math.min(remaining(),Math.max(Math.floor(work/8),64*P.length(s))),maxBackdoor:0});used+=a.metrics.total;attempts.push({method:"renamable-horn",status:a.status,reason:a.reason??null,work:a.metrics.total});
 if(a.status==="SAT"||a.status==="UNSAT")return {...a,metrics:{work:used,cap:work,attempts}};
 if(a.reason!=="backdoor-cap"||!a.obstructions?.length)return unknown(a.reason??"recognition");
 const core=a.obstructions[0],audit={};
 const obstruction={source,status:"OBSTRUCTION",cores:[core],lower:1};
 const yes=A.verify(s,obstruction,remaining(),audit);used+=audit.work??0;if(!yes)return unknown("obstruction-qualification");
 const focus=[...new Set(core.paths.flatMap(path=>path.map(e=>e.id)))];
 const t=contract(s,{work:Math.min(remaining(),Math.max(Math.floor(work/4),32*P.length(s))),focus});used+=t.metrics.total;attempts.push({method:"consensus-contraction",status:t.status,reason:t.reason??null,work:t.metrics.total,contractions:t.metrics.contractions});
 if(t.status!=="translated")return unknown(t.reason,{obstruction});
 // An obstruction packing is a mathematical constraint on the algorithm
 // language, not a SAT refutation. If enough disjoint cores are found,
 // a bounded deletion-backdoor compiler cannot meet this intention.
 if(t.metrics.contractions===0){
 const bound=Math.min(12,Math.floor(Math.log2(P.length(t.reduced))));
 if(bound<t.reduced.n){
 const gate=A.run(t.reduced,{mode:"packing",stopAfter:bound+1,work:Math.min(P.cap(t.reduced),Math.max(0,remaining()-reserve),Math.floor(work/4))});used+=gate.metrics.total;
 attempts.push({method:"algorithm-space-gate",status:gate.status,reason:gate.reason??null,work:gate.metrics.total,lower:gate.lower??null,bound});
 if(gate.status==="OBSTRUCTION"&&gate.lower>bound){
   // A source-qualified obstruction to the chosen algorithm is a routing
   // signal, not a contradiction of the original mathematical intention.
   const excluded={obstruction,translation:t,translationMetrics:t.metrics,gate};
   let route=null;
   if(routeExcluded && remaining()>reserve){
     const conditional=routePolicy==="conditional-product",symbolic=routePolicy==="symbolic-quotient",higher=routePolicy==="higher-affine";
     const q=higher
       ?T.run(s,t.reduced,gate,{work:remaining()-reserve,seed,maxCandidates:Math.min(24,s.n)})
       :symbolic
         ?S.run(s,t.reduced,gate,{work:remaining()-reserve,seed,maxCandidates:Math.min(24,s.n)})
         :conditional
           ?G.run(s,t.reduced,gate,{work:remaining()-reserve,seed,maxCandidates:Math.min(24,s.n)})
           :P.run(s,{policy:"composed",work:remaining()-reserve,seed});
     used+=q.metrics.work;
     const method=higher?"obstruction-routed-higher-affine":symbolic?"obstruction-routed-symbolic":conditional?"obstruction-routed-product":"obstruction-routed-composed";
     attempts.push({method,status:q.status,reason:q.reason??null,work:q.metrics.work});
     route={status:q.status,reason:q.reason??null,work:q.metrics.work,...(higher||symbolic||conditional?{plan:q.plan??null}:{})};
     if(q.status==="SAT"||q.status==="UNSAT")
       return {source,status:q.status,method:higher?"obstruction-higher-affine":symbolic?"obstruction-symbolic-quotient":conditional?"obstruction-conditional-product":"obstruction-portfolio",
         ...(higher?{higher:q}:symbolic?{symbolic:q}:conditional?{section:q}:{fallback:q}),...excluded,metrics:{work:used,cap:work,attempts}};
   }
   return unknown("language-excluded",{...excluded,...(route?{route}:{})});
  }
 }
 }
 // A failed gate is only an observation; a bounded compiler may still
 // construct a valid alternative. All attempts share the remaining meter.
 const q=A.run(t.reduced,{work:Math.min(P.cap(t.reduced),Math.max(0,remaining()-reserve))});used+=q.metrics.total;attempts.push({method:"horn-fiber-compiler",status:q.status,reason:q.reason??null,work:q.metrics.total,backdoor:q.backdoor?.length??null,analyses:q.metrics.analyses});
 if(q.status==="SAT")return sat(q.witness,"consensus-horn",{translation:t,obstruction,backdoor:q.backdoor,signs:q.signs});
 if(q.status==="UNSAT")return {source,status:"UNSAT",method:"consensus-horn",translation:t,obstruction,decision:q,metrics:{work:used,cap:work,attempts}};
 return unknown(q.reason??"fiber-refusal",{obstruction,translationMetrics:t.metrics,backdoor:q.backdoor});
}
function verifyFailure(s,r,work=P.cap(s),audit={}){
 audit.work=0;try{
 if(!valid(s)||!Number.isSafeInteger(work)||work<0||work>P.cap(s)||r?.source!==bind(s)||r.status!=="UNKNOWN"||r.reason!=="language-excluded"||r.gate?.status!=="OBSTRUCTION")return false;
 const a={};const yes=verifyTranslation(s,r.translation,work,a);audit.work=a.work;if(!yes)return false;
 const t=r.translation.reduced,b={};const bound=Math.min(12,Math.floor(Math.log2(P.length(t))));
 if(r.gate.lower<=bound)return false;
 const ok=A.verify(t,r.gate,Math.min(P.cap(t),work-a.work),b);audit.work+=b.work??0;return ok;
 }catch{return false;}
}
return {contract,verifyTranslation,run,verify,verifyFailure};
}
module.exports=makeFormation(require('./intention_portfolio.js'),require('./residual_potential.js'),require('./language_obstruction.js'),require('./conditional_product_ground.js'),require('./symbolic_separator_ground.js'),require('./higher_affine_ground.js'),require('./affine_hot_start.js'));
