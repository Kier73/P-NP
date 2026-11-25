// DGN-016: local E-CPU-style qualified candidate Ground frontier.
function makeFabric(D,A,O,G,C){
"use strict";
const copy=x=>JSON.parse(JSON.stringify(x)),same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),bind=s=>JSON.stringify({kind:s.kind,n:s.n,clauses:s.clauses});
const valid=s=>s?.kind==="cnf"&&Number.isInteger(s.n)&&s.n>=1&&s.n<=512&&Array.isArray(s.clauses)&&s.clauses.length<=4088&&s.clauses.every(c=>Array.isArray(c)&&c.length<=8&&c.every(l=>Number.isInteger(l)&&l!==0&&Math.abs(l)<=s.n));
const key=(a,b)=>JSON.stringify([a,b]),integer=x=>Number.isSafeInteger(x)&&x>=0&&x<=20000000;
const modes=["dense","affine","overlap","shared-dense","residual-dense"];
function meter(limit){if(!integer(limit))throw Error("budget-config");return {work:0,left(){return limit-this.work},tick(n=1){if(!integer(n)||n>this.left())throw Error("budget");this.work+=n}}}
function coordinates(s,K){return Array.isArray(K)&&K.length<=8&&K.every((v,i)=>Number.isInteger(v)&&v>=1&&v<=s.n&&(!i||K[i-1]<v))}
function conditioned(s,K,lane){return {kind:"cnf",n:s.n,clauses:[...s.clauses,...K.map((v,i)=>[((lane>>i)&1)?v:-v])]}}
function describe(s,K){if(!valid(s)||!coordinates(s,K))throw Error("source");return {version:"DGN-016-frontier-v1",source:bind(s),coordinates:K.slice(),lanes:2**K.length}}
function request(f,lane,epoch,host,mode,work,verification){
 return {version:"DGN-016-request-v1",frontier:f,lane,epoch,host,mode,work,verification};
}
function isDense(mode){return mode==="dense"||mode==="shared-dense"}
function input(s,q){const t=conditioned(s,q.frontier.coordinates,q.lane);if(q.mode==="shared-dense")t.clauses.push(...q.ledger.clauses);return t}

function residual(s,q,T,checker){
 const K=q.frontier.coordinates,L=new Map(K.map((v,i)=>[v,(q.lane>>i)&1])),remaining=[],idx=new Map();
 for(let v=1;v<=s.n;v++){T.tick();if(!L.has(v)){remaining.push(v);idx.set(v,remaining.length)}}
 const seen=new Map();
 for(const c of s.clauses){
  T.tick(c.length+1);let a=[];
  if(checker){let sat=false;for(const l of c){let v=Math.abs(l);if(L.has(v)){if(L.get(v)===Number(l>0))sat=true}else a.push(Math.sign(l)*idx.get(v))}if(sat)continue}
  else{if(c.some(l=>L.get(Math.abs(l))===Number(l>0)))continue;a=c.filter(l=>!L.has(Math.abs(l))).map(l=>Math.sign(l)*idx.get(Math.abs(l)))}
  const z=[...new Set(a)].sort((a,b)=>a-b);if(z.some(l=>z.includes(-l)))continue;seen.set(z.join(","),z)
 }
 let clauses=[...seen.values()].sort((a,b)=>a.length-b.length||(a.join(",")<b.join(",")?-1:a.join(",")>b.join(",")?1:0));
 if(!remaining.length)clauses.push([1]);
 return {kind:"cnf",n:Math.max(1,remaining.length),clauses};
}
function executeResidual(q,s,cache){
 const T=meter(q.work);let r=null;
 try{const t=residual(s,q,T,false);T.tick();const old=cache.get(bind(t));
  if(old)return {version:"DGN-016-receipt-v1",request:copy(q),status:"exact",count:old.count,proof:copy(old),producer:T.work,verification:0,reason:null,reused:true};
  r=D.solve(t,{work:T.left(),verification:q.verification});T.tick(r.metrics?.work??0);
  return {version:"DGN-016-receipt-v1",request:copy(q),status:r.status,count:r.status==="exact"?r.count:null,proof:r.status==="exact"?r:null,producer:T.work,verification:r.verificationWork??0,reason:r.reason??null,reused:false};
 }catch(e){if(e.message!=="budget")throw e;return {version:"DGN-016-receipt-v1",request:copy(q),status:"UNKNOWN",count:null,proof:null,producer:T.work,verification:r?.verificationWork??0,reason:"budget",reused:false}}
}

function execute(q,s,cache){
 if(q.mode==='residual-dense')return executeResidual(q,s,cache);
 const t=input(s,q);
 const r=isDense(q.mode)?D.solve(t,{work:q.work,verification:q.verification}):(q.mode==="affine"?A:A.overlap).run(t,{work:q.work,verification:q.verification});
 const p=isDense(q.mode)?(r.metrics?.work??0):(r.metrics?.producer??0),v=isDense(q.mode)?(r.verificationWork??0):(r.metrics?.verification??0);
 return {version:"DGN-016-receipt-v1",request:copy(q),status:r.status,count:r.status==="exact"?r.count:null,proof:r.status==="exact"?r:null,producer:p,verification:v,reason:r.reason??null};
}
function checkProof(s,r,V,cache){
 const q=r.request,a={work:0};let ok;
 if(q.mode==="residual-dense"){
  const t=residual(s,q,V,true),k=bind(t);V.tick();const old=cache.get(k);
  if(!r.proof||r.proof.count!==r.count||typeof r.count!=="string"||!/^(0|[1-9][0-9]*)$/.test(r.count))return false;
  if(old&&same(old,r.proof))return true;
  ok=D.verify(t,r.proof,V.left(),a);V.tick(a.work);if(ok&&cache.size<256)cache.set(k,copy(r.proof));return ok;
 }
 if(q.mode==="shared-dense"){if(!G.verifyLedger(s,q.ledger,V.left(),a)){V.tick(a.work);return false}V.tick(a.work);a.work=0;if(q.ledger.clauses.some(c=>c.length>12)||s.clauses.length+q.frontier.coordinates.length+q.ledger.clauses.length>50000)return false}
 const t=input(s,q);
 if(isDense(q.mode))ok=D.verify(t,r.proof,V.left(),a);
 else ok=(q.mode==="affine"?A:A.overlap).verify(t,r.proof,{verification:V.left(),telemetry:a});
 V.tick(a.work);
 return ok&&r.proof.count===r.count&&typeof r.count==="string"&&/^(0|[1-9][0-9]*)$/.test(r.count);
}
function legalReceipt(r,q){
 return r?.version==="DGN-016-receipt-v1"&&same(r.request,q)&&integer(r.producer)&&r.producer<=q.work&&integer(r.verification)&&r.verification<=q.verification&&["exact","UNKNOWN"].includes(r.status);
}
function open(s,K,{work=3000000,verification=6000000,hosts=[{id:"cpu-a",modes:["dense","affine"]},{id:"cpu-b",modes:["dense","overlap"]}]}={}){
 const S=copy(s),f=describe(S,K),T=meter(work),V=meter(verification),registry=new Map(),lanes=Array.from({length:f.lanes},()=>({epoch:0,pending:null,accepted:null})),attempts=[];
 if(!Array.isArray(hosts)||!hosts.length||hosts.length>64)throw Error("hosts");
 for(const h of hosts){if(typeof h.id!=="string"||!h.id||registry.has(h.id)||!Array.isArray(h.modes)||!h.modes.length||h.modes.some(m=>!modes.includes(m)))throw Error("hosts");registry.set(h.id,new Set(h.modes))}
 const cache=new Map();let reservedP=0,reservedV=0,ledger={source:bind(S),revision:0,clauses:[]};
 function assign(lane,host,mode,p,v){
  if(!Number.isInteger(lane)||lane<0||lane>=lanes.length||!registry.get(host)?.has(mode)||!integer(p)||!integer(v)||!p||!v)return {status:"REFUSED",reason:"admission"};
  const a=lanes[lane];if(a.accepted||a.pending)return {status:"REFUSED",reason:"lane-state"};
  // Reserve a second verifier allowance for receiver qualification.
  if(p>T.left()-reservedP||2*v>V.left()-reservedV)return {status:"REFUSED",reason:"budget"};
  const q=request(f,lane,++a.epoch,host,mode,p,v);if(mode==="shared-dense")q.ledger=copy(ledger);a.pending=q;a.started=false;reservedP+=p;reservedV+=2*v;
  return {status:"assigned",request:copy(q)};
 }
 function abandon(q){
  const a=lanes[q?.lane];if(!a||!a.pending||!same(a.pending,q))return {status:"REFUSED",reason:"stale"};
  // Unknown expenditure: charge the full reservation, never reclaim it.
  reservedP-=q.work;reservedV-=2*q.verification;T.tick(q.work);V.tick(2*q.verification);a.pending=null;
  attempts.push({lane:q.lane,epoch:q.epoch,host:q.host,mode:q.mode,status:"abandoned",producer:q.work,verification:2*q.verification});
  return {status:"abandoned"};
 }
 function accept(r){
  const q=r?.request,a=lanes[q?.lane];if(!a||!a.pending||!same(a.pending,q)||!legalReceipt(r,a.pending))return {status:"REFUSED",reason:"stale-or-malformed"};
  reservedP-=q.work;reservedV-=2*q.verification;T.tick(r.producer);V.tick(r.verification);a.pending=null;
  const C=meter(q.verification);let status=r.status;
  if(status==="exact"){try{if(!checkProof(S,r,C,cache))status="REFUSED"}catch{status="REFUSED"}}
  V.tick(C.work);attempts.push({lane:q.lane,epoch:q.epoch,host:q.host,mode:q.mode,status,producer:r.producer,verification:r.verification+C.work,...(q.mode==="residual-dense"?{reused:r.reused===true}:{})});
  if(status==="exact")a.accepted=copy(r);
  return {status};
 }
 function dispatch(q){const a=lanes[q?.lane];if(!a?.pending||!same(a.pending,q)||a.started)return {status:"REFUSED",reason:"execution-admission"};a.started=true;return execute(q,S,cache)}
 function run(lane,host,mode,p,v){const a=assign(lane,host,mode,p,v);return a.status==="assigned"?accept(dispatch(a.request)):a}
 function snapshot(){
  const receipts=lanes.flatMap(a=>a.accepted?[copy(a.accepted)]:[]),missing=lanes.flatMap((a,i)=>a.accepted?[]:[i]),lower=receipts.reduce((z,r)=>z+BigInt(r.count),0n);
  return {version:"DGN-016-result-v1",frontier:copy(f),status:missing.length?"UNKNOWN":"exact",count:missing.length?null:String(lower),lowerBound:String(lower),missing,receipts,metrics:{producer:T.work,verification:V.work,reservedP,reservedV,attempts:copy(attempts)}};
 }
 function learn(lane,host,p,v,{cap=64}={}){
  if(!Number.isInteger(lane)||lane<0||lane>=lanes.length||!registry.get(host)?.has("shared-dense")||!integer(p)||!integer(v)||!p||!v)return {status:"REFUSED",reason:"admission"};
  if(p>T.left()-reservedP||2*v>V.left()-reservedV)return {status:"REFUSED",reason:"budget"};
  const L=K.map((x,i)=>((lane>>i)&1)?x:-x),t=conditioned(S,K,lane);t.clauses.push(...ledger.clauses);
  const r=C.solve(t,{work:p,verification:v,retainLearned:true}),pw=r.metrics?.work??0,vw=r.verificationWork??0;T.tick(pw);V.tick(vw);
  const candidates=r.learned||r.consequences||[],q=G.qualifyCandidates(S,ledger,candidates,L,{work:v,cap});V.tick(q.work);
  if(q.status==="exact")ledger=copy(q.snapshot);
  const a={lane,host,mode:"learn",status:q.status,producer:pw,verification:vw+q.work,decision:r.decision??"UNKNOWN",candidates:candidates.length,added:q.added??0,tests:q.tests??0,revision:ledger.revision,ledgerSize:ledger.clauses.length,transferBytes:JSON.stringify(candidates).length};attempts.push(a);return copy(a);
 }
 function observe(lane,{work=600000,verification=1200000}={}){
  const r=lanes[lane]?.accepted;if(!r||!isDense(r.request.mode))return {status:"UNKNOWN",reason:"no-dense-ground"};
  return O.open(input(S,r.request),r.proof,{work,verification});
 }
 return {assign,abandon,accept,run,snapshot,observe,learn,ledger:()=>copy(ledger),execute:dispatch};
}
function verify(s,r,{verification=12000000,telemetry=null}={}){
 let V;try{V=meter(verification);if(!valid(s)||r?.version!=="DGN-016-result-v1"||!coordinates(s,r.frontier?.coordinates)||!same(r.frontier,describe(s,r.frontier.coordinates))||!Array.isArray(r.receipts)||r.receipts.length>r.frontier.lanes)return false;
 const seen=new Set(),cache=new Map();let lower=0n;
 for(const x of r.receipts){const q=x.request;V.tick();if(!q||!same(q.frontier,r.frontier)||q.version!=="DGN-016-request-v1"||!Number.isInteger(q.lane)||q.lane<0||q.lane>=r.frontier.lanes||seen.has(q.lane)||!Number.isSafeInteger(q.epoch)||q.epoch<1||typeof q.host!=="string"||!q.host||!modes.includes(q.mode)||!integer(q.work)||!integer(q.verification)||!legalReceipt(x,q)||x.status!=="exact"||!checkProof(s,x,V,cache))return false;seen.add(q.lane);lower+=BigInt(x.count)}
 const missing=Array.from({length:r.frontier.lanes},(_,i)=>i).filter(i=>!seen.has(i));
 return same(missing,r.missing)&&r.lowerBound===String(lower)&&r.status===(missing.length?"UNKNOWN":"exact")&&r.count===(missing.length?null:String(lower));
 }catch{return false}finally{if(telemetry&&V)telemetry.work=V.work}
}
function preview(s,K,lane,{work=600000,independent=false}={}){
 const T=meter(work),f=describe(s,K);if(!Number.isInteger(lane)||lane<0||lane>=f.lanes)throw Error("lane");
 try{const q=residual(s,{frontier:f,lane},T,independent);return {status:"exact",source:q,work:T.work}}
 catch(e){if(e.message==="budget")return {status:"UNKNOWN",reason:"budget",work:T.work};throw e}
}
return {open,verify,preview};
}
module.exports=makeFabric(require('../../adaptive-interpreter/src/dense_count.js'),require('./affine_hull_ground.js'),require('./computation_observer.js'),require('../../adaptive-interpreter/src/ground_memory.js'),require('../../adaptive-interpreter/src/conflict_ground.js'));
