// SG-030: utility-directed semantic memory and incremental qualified revision admission.
function makeUtility(C,M){
"use strict";
const bind=s=>JSON.stringify({kind:s.kind,n:s.n,clauses:s.clauses}),copy=x=>JSON.parse(JSON.stringify(x)),same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const valid=s=>s?.kind==="cnf"&&Number.isInteger(s.n)&&s.n>=1&&s.n<=4096&&Array.isArray(s.clauses)&&s.clauses.length<=50000&&s.clauses.every(c=>Array.isArray(c)&&c.length<=12&&c.every(l=>Number.isInteger(l)&&l!==0&&Math.abs(l)<=s.n));
const budget=x=>Number.isSafeInteger(x)&&x>=0&&x<=20000000;
const weight=s=>s.n+s.clauses.reduce((a,c)=>a+c.length+1,0);
const holds=(s,w)=>Array.isArray(w)&&w.length===s.n&&w.every(b=>b===0||b===1)&&s.clauses.every(c=>c.some(l=>w[Math.abs(l)-1]===Number(l>0)));
const sum=o=>Object.values(o).reduce((a,b)=>a+b,0);
function form(s,ledger,verification){
 const a={work:0};if(!valid(s)||ledger!==null&&!M.verifyLedger(s,ledger,verification,a))return null;
 const S={kind:"cnf",n:s.n,clauses:[...s.clauses,...(ledger?.clauses||[]).filter(c=>c.length<=12)]};
 const clauses=[...S.clauses.map(c=>c.slice()),...S.clauses.map(c=>c.map(l=>Math.sign(l)*(Math.abs(l)+s.n)))];
 let n=3*s.n,d=[];for(let v=1;v<=s.n;v++){let x=v,y=v+s.n,z=2*s.n+v;d.push(z);clauses.push([x,y,-z],[-x,-y,-z],[x,-y,z],[-x,y,z]);}
 let a0=d[0];for(let i=1;i<d.length;i++){let b=d[i],z=++n;clauses.push([-z,a0,b],[z,-a0],[z,-b]);a0=z;}clauses.push([a0]);
 const base={kind:"cnf",n,clauses};return valid(base)?{base,construction:weight(S)+weight(base),ledgerAdmission:a.work}:null;
}
function assumptions(s,q){
 if(!q||!Array.isArray(q.inputs)||!q.inputs.every((v,i)=>Number.isInteger(v)&&v>=1&&v<=s.n&&(!i||q.inputs[i-1]<v))||!(q.target===null||Number.isInteger(q.target)&&q.target>=1&&q.target<=s.n&&!q.inputs.includes(q.target)))throw Error("intention");
 return [...q.inputs.map(v=>-2*s.n-v),...(q.target===null?[]:[2*s.n+q.target])];
}
function source(base,L){return {kind:"cnf",n:base.n,clauses:[...base.clauses,...L.map(l=>[l])]};}
function pairValid(q,x,y){return q.inputs.every(v=>x[v-1]===y[v-1])&&(q.target===null?!same(x,y):x[q.target-1]!==y[q.target-1]);}
function cost(){return {construction:0,ledgerAdmission:0,preparation:0,producer:0,solverVerification:0,admission:0,lookup:0,maintenance:0,policy:0};}
function add(a,b){for(const k of Object.keys(a))a[k]+=b[k]||0;return a;}
// An independently admitted, source-pinned revision stream. The authority is
// the local closure, not a serialized revision number. Only root receipts can
// introduce witnesses; reference receipts never introduce new models.
function open(s,{ledger=null,verification=20000000}={}){
 if(!budget(verification))throw Error("budget");
 const S=copy(s),L0=copy(ledger),F=form(S,L0,verification);if(!F)return {status:"UNKNOWN",reason:"source-refused"};
 const roots=new Map(),history=[],base=F.base,sourceId=bind(S),t=cost();t.construction=F.construction;t.ledgerAdmission=F.ledgerAdmission;
 function apply(receipt,{expectedRevision=history.length,verification:V=verification}={}){
  if(expectedRevision!==history.length)return {status:"UNKNOWN",reason:"stale-revision",work:0};
  let w=0;
  try{
   if(!budget(V)||!receipt||receipt.revision!==history.length+1||history.length>=4096||!["SAT","UNSAT","UNKNOWN"].includes(receipt.status))throw Error("receipt");
   const q=receipt.intention,L=assumptions(S,q);w+=1+L.length;
   let entry=null;
   if(receipt.kind==="pair"){
    if(receipt.status!=="SAT"||!Array.isArray(receipt.refs)||receipt.refs.length!==2)throw Error("pair");
    const ws=receipt.refs.map(r=>{if(!r||!["x","y"].includes(r.side)||!Number.isInteger(r.revision))throw Error("reference");const old=roots.get(r.revision);if(old?.status!=="SAT")throw Error("reference");return old[r.side];});
    w+=S.n+L.length;if(!pairValid(q,...ws))throw Error("pair");
   }else if(receipt.kind==="implication"){
    const old=roots.get(receipt.ref);if(receipt.status!=="UNSAT"||old?.status!=="UNSAT")throw Error("reference");
    w+=1+old.L.length*L.length;if(!old.L.every(l=>L.includes(l)))throw Error("implication");
   }else if(receipt.kind==="root"){
    if(receipt.status==="SAT"){
     w+=2*weight(S)+S.n;if(!holds(S,receipt.x)||!holds(S,receipt.y)||!pairValid(q,receipt.x,receipt.y))throw Error("witness");
     entry={status:"SAT",x:copy(receipt.x),y:copy(receipt.y)};
    }else if(receipt.status==="UNSAT"){
     const z=source(base,L),a={work:0};w+=weight(z);
     if(w>V||receipt.proof?.decision!=="UNSAT"||!C.verify(z,receipt.proof,V-w,a)){w+=a.work;throw Error("proof");}
     w+=a.work;entry={status:"UNSAT",L};
    }
   }else throw Error("kind");
   if(w>V)throw Error("work");
   const r=copy(receipt);if(entry)roots.set(r.revision,entry);history.push(r);t.admission+=w;
   return {status:"admitted",revision:history.length,work:w};
  }catch(e){return {status:"UNKNOWN",reason:e.message,work:w};}
 }
 return {status:"admitted",apply,revision:()=>history.length,checkpoint:()=>({source:sourceId,ledger:copy(L0),rows:copy(history)}),cost:()=>copy(t),base:()=>copy(base)};
}
// Full independent import is deliberately charged. A trusted live handle
// can instead admit only a delta; no claim of free restart is made.
function restore(s,checkpoint,{verification=20000000}={}){
 const h=open(s,{ledger:checkpoint?.ledger??null,verification});if(h.status!=="admitted"||checkpoint?.source!==bind(s)||!Array.isArray(checkpoint.rows)||checkpoint.rows.length>4096)return {status:"UNKNOWN",reason:"checkpoint-refused"};
 for(const r of checkpoint.rows)if(h.apply(r,{verification}).status!=="admitted")return {status:"UNKNOWN",reason:"checkpoint-refused",cost:h.cost()};
 return h;
}
function run(s,intentions,{ledger=null,mode="utility",capacity=8,proofCapacity=8,calibration=4,work=1000000,verification=20000000,batchSize=4}={}){
 if(!valid(s)||!Array.isArray(intentions)||!intentions.length||intentions.length>128||!["cold","all","bounded","utility"].includes(mode)||!Number.isInteger(capacity)||capacity<1||capacity>256||!Number.isInteger(proofCapacity)||proofCapacity<1||proofCapacity>256||!Number.isInteger(calibration)||calibration<0||calibration>128||!Number.isInteger(batchSize)||batchSize<1||batchSize>128||!budget(work)||!budget(verification))throw Error("options");
 const h=open(s,{ledger,verification});if(h.status!=="admitted")return h;
 const base=h.base(),t=h.cost(),models=new Map(),proofs=[],rows=[],stats={attempts:0,hits:0,lookup:0,rootCost:0,roots:0},observations=[];let evicted=0,duplicates=0,dominated=0,skipped=0,highModels=0,highProofs=0;
 const cap=mode==="all"?256:capacity,pcap=mode==="all"?128:proofCapacity;
 function trimModels(){
  while(models.size>cap){let worst=null;for(const e of models.values()){t.maintenance++;if(!worst||e.hits<worst.hits||e.hits===worst.hits&&e.last<worst.last)worst=e;}models.delete(worst.key);evicted++;}
 }
 function remember(w,ref,i){
  t.maintenance+=s.n+1;const key=w.join(""),old=models.get(key);if(old){duplicates++;return;}
  models.set(key,{key,w:w.slice(),ref,hits:0,last:i});trimModels();
 }
 function rememberProof(L,rev,i){
  // A weaker assumption set subsumes a stronger UNSAT implication.
  for(const p of proofs){t.maintenance+=1+p.L.length*L.length;if(p.L.every(l=>L.includes(l))){dominated++;return;}}
  for(let j=proofs.length-1;j>=0;j--){const p=proofs[j];t.maintenance+=1+p.L.length*L.length;if(L.every(l=>p.L.includes(l))){proofs.splice(j,1);dominated++;}}
  proofs.push({L,rev,hits:0,last:i});
  while(proofs.length>pcap){let k=0;for(let j=1;j<proofs.length;j++){t.maintenance++;if(proofs[j].hits<proofs[k].hits||proofs[j].hits===proofs[k].hits&&proofs[j].last<proofs[k].last)k=j;}proofs.splice(k,1);evicted++;}
 }
 function lookup(q,L,i){
  for(const p of proofs){t.lookup+=1+p.L.length*L.length;if(p.L.every(l=>L.includes(l))){p.hits++;p.last=i;return {kind:"implication",status:"UNSAT",ref:p.rev};}}
  const buckets=new Map();
  for(const e of models.values()){
   const sig=q.inputs.map(v=>e.w[v-1]).join(""),old=buckets.get(sig);t.lookup+=1+q.inputs.length;
   if(!old){buckets.set(sig,e);continue;}t.lookup+=q.target===null?s.n:1;
   if(q.target===null?old.key!==e.key:old.w[q.target-1]!==e.w[q.target-1]){
    old.hits++;e.hits++;old.last=e.last=i;return {kind:"pair",status:"SAT",refs:[old.ref,e.ref]};
   }
  }return null;
 }
 for(let i=0;i<intentions.length;i++){
  const q=copy(intentions[i]),L=assumptions(s,q),before=sum(t);let hit=null,attempt=false,predicted=null;
  // Online decision based solely on prefix evidence. A smoothed hit rate,
  // measured root costs, measured lookup costs and periodic exploration.
  // No cold shadow solve is available to the policy.
  if(mode!=="cold"){
   t.policy+=6;const populated=models.size+proofs.length>0;
   if(mode==="utility"){
    const p=(stats.hits+1)/(stats.attempts+2),root=stats.roots?stats.rootCost/stats.roots:0,scan=stats.attempts?stats.lookup/stats.attempts:0;
    predicted=Math.round(p*root-scan);
    attempt=populated&&(i<calibration||predicted>0||i%4===0);
    if(populated&&!attempt)skipped++;
   }else attempt=populated;
   if(attempt){const old=t.lookup;hit=lookup(q,L,i);stats.attempts++;stats.lookup+=t.lookup-old;if(hit)stats.hits++;}
  }
  let r={revision:i+1,intention:q,...(hit??{kind:"root",status:"UNKNOWN"})};
  if(!hit){
   const z=source(base,L);t.preparation+=weight(z);
   const d=C.solve(z,{work,verification});t.producer+=d.metrics?.work??0;t.solverVerification+=d.verificationWork??0;
   if(d.status==="exact"){r.status=d.decision;if(d.decision==="SAT"){r.x=d.witness.slice(0,s.n);r.y=d.witness.slice(s.n,2*s.n);}else r.proof=d;}
   stats.roots++;stats.rootCost+=weight(z)+(d.metrics?.work??0)+(d.verificationWork??0);
  }
  const a=h.apply(r,{expectedRevision:i,verification});if(a.status!=="admitted")return {status:"UNKNOWN",reason:"admission-refused",at:i,receipt:r,admission:a};
  t.admission+=a.work;
  if(mode!=="cold"&&r.kind==="root"){
   if(r.status==="SAT"){remember(r.x,{revision:i+1,side:"x"},i);remember(r.y,{revision:i+1,side:"y"},i);}
   if(r.status==="UNSAT")rememberProof(L,i+1,i);
  }
  highModels=Math.max(highModels,models.size);highProofs=Math.max(highProofs,proofs.length);
  rows.push(r);observations.push({revision:i+1,status:r.status,kind:r.kind,attempt,predicted,work:sum(t)-before});
 }
 // Measure logical batches admitted into a separately opened live observer.
 // No full-history revalidation between batches; the independent observer
 // retains its own verified state. Compare to repeated cold restore.
 const cp=h.checkpoint(),live=open(s,{ledger,verification}),batch=[];
 if(live.status!=="admitted")throw Error("observer");
 let repeated=0;
 for(let i=0;i<rows.length;i+=batchSize){
  const end=Math.min(rows.length,i+batchSize);
  for(const r of rows.slice(i,end))if(live.apply(r,{expectedRevision:live.revision(),verification}).status!=="admitted")throw Error("delta");
  const full=restore(s,{source:cp.source,ledger:cp.ledger,rows:rows.slice(0,end)},{verification});if(full.status!=="admitted")throw Error("replay");
  repeated+=sum(full.cost());batch.push({revision:end,incremental:sum(live.cost()),repeated});
 }
 const peer=live.cost(),held=observations.slice(calibration);
 return {status:"verified",mode,checkpoint:cp,observations,cost:t,total:sum(t),withIndependentObserver:sum(t)+sum(peer),peer,repeatedReplay:repeated,batch,exact:rows.filter(r=>r.status!=="UNKNOWN").length,reused:rows.filter(r=>r.kind!=="root").length,heldOut:{exact:held.filter(r=>r.status!=="UNKNOWN").length,reused:held.filter(r=>r.kind!=="root").length,work:held.reduce((a,b)=>a+b.work,0)},memory:{models:models.size,proofs:proofs.length,highModels,highProofs,evicted,duplicates,dominated,skipped,activeBytes:JSON.stringify({models:[...models.values()],proofs}).length,checkpointBytes:JSON.stringify(cp).length}};
}
return {open,restore,run};
}
module.exports=makeUtility(require('./conflict_ground.js'),require('./ground_memory.js'));
