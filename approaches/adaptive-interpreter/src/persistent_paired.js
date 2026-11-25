// SG-029: persistent paired-source observations with qualified clause and semantic memory.
function makePersistent(C,M){
"use strict";
const bind=s=>JSON.stringify({kind:s.kind,n:s.n,clauses:s.clauses}),copy=x=>JSON.parse(JSON.stringify(x)),same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const valid=s=>s?.kind==="cnf"&&Number.isInteger(s.n)&&s.n>=1&&s.n<=4096&&Array.isArray(s.clauses)&&s.clauses.length<=50000&&s.clauses.every(c=>Array.isArray(c)&&c.length<=12&&c.every(l=>Number.isInteger(l)&&l&&Math.abs(l)<=s.n));
const limit=x=>Number.isSafeInteger(x)&&x>=0&&x<=20000000,coords=(s,T)=>Array.isArray(T)&&T.every((v,i)=>Number.isInteger(v)&&v>=1&&v<=s.n&&(!i||T[i-1]<v));
const weight=s=>s.n+s.clauses.reduce((a,c)=>a+c.length+1,0);
const holds=(s,w)=>Array.isArray(w)&&w.length===s.n&&w.every(b=>b===0||b===1)&&s.clauses.every(c=>c.some(l=>w[Math.abs(l)-1]===Number(l>0)));
function form(s,ledger,verification,audit){
 if(!valid(s))return null;
 if(ledger!==null&&!M.verifyLedger(s,ledger,verification,audit))return null;
 const S={kind:"cnf",n:s.n,clauses:[...s.clauses,...(ledger?.clauses||[]).filter(c=>c.length<=12)]};
 const clauses=[...S.clauses.map(c=>c.slice()),...S.clauses.map(c=>c.map(l=>Math.sign(l)*(Math.abs(l)+s.n)))];
 let n=3*s.n,ds=[];
 for(let v=1;v<=s.n;v++){const x=v,y=v+s.n,d=v+2*s.n;ds.push(d);clauses.push([x,y,-d],[-x,-y,-d],[x,-y,d],[-x,y,d]);}
 // A permanent requirement of at least one difference. Each auxiliary
 // is exactly the OR of its children, and the final root is true.
 let a=ds[0];for(let i=1;i<ds.length;i++){const b=ds[i],z=++n;clauses.push([-z,a,b],[z,-a],[z,-b]);a=z;}clauses.push([a]);
 const base={kind:"cnf",n,clauses};return valid(base)?{base,construction:weight(S)+weight(base)}:null;
}
function assumptions(s,q){
 if(!q||!coords(s,q.inputs)||!(q.target===null||Number.isInteger(q.target)&&q.target>=1&&q.target<=s.n&&!q.inputs.includes(q.target)))throw Error("intention");
 return [...q.inputs.map(v=>-2*s.n-v),...(q.target===null?[]:[2*s.n+q.target])];
}
const satisfies=(w,L)=>L.every(l=>w[Math.abs(l)-1]===Number(l>0));
const subset=(A,B)=>A.every(l=>B.includes(l));
function sourceFor(base,rows,L){return {kind:"cnf",n:base.n,clauses:[...base.clauses,...rows.filter(c=>c.length<=12),...L.map(l=>[l])]};}
function empty(base){return {source:bind(base),revision:0,clauses:[]};}
function zero(){return {construction:0,originalAdmission:0,openAdmission:0,queryPreparation:0,cacheScan:0,producer:0,decisionVerification:0,learning:0,checkpoint:0,replayConstruction:0,replayOriginalAdmission:0,replayLedger:0,replayPreparation:0,replayDecisions:0,replayCache:0,resumeAdmission:0};}
function total(t){return Object.values(t).reduce((a,b)=>a+b,0);}
function makePair(x,y){return {x:x.slice(),y:y.slice(),difference:x.flatMap((b,i)=>b!==y[i]?[i+1]:[])};}
function result(s,w,L){return makePair(w.slice(0,s.n),w.slice(s.n,2*s.n));}
const reused=q=>q.reused!==undefined||q.pairRefs!==undefined;
function atlasLookup(s,intention,rows,roots,t){
 // A signature bucket contains a previously verified source model. For a
 // single target, distinct target bits suffice; for a key, distinct models.
 const buckets=new Map();
 for(const i of roots){const r=rows[i];if(r.status!=="SAT")continue;
  for(const side of ["x","y"]){const w=r.pair[side],sig=intention.inputs.map(v=>w[v-1]).join(""),old=buckets.get(sig);t.cacheScan+=intention.inputs.length+1;
   if(!old){buckets.set(sig,{i,side,w});continue;}
   t.cacheScan+=intention.target===null?s.n:1;
   if(intention.target===null?!same(old.w,w):old.w[intention.target-1]!==w[intention.target-1]){
    t.cacheScan+=s.n;return {refs:[{row:old.i,side:old.side},{row:i,side}],pair:makePair(old.w,w)};
   }
  }
 }return null;
}
function run(s,intentions,{ledger=null,mode="cold",work=1000000,verification=20000000,learning=2000000,initial=null,prior=null}={}){
 if(!valid(s)||!Array.isArray(intentions)||!intentions.length||intentions.length>128||!["cold","ledger","cache","hybrid","atlas"].includes(mode)||!limit(work)||!limit(verification)||!limit(learning))throw Error("options");
 const t=zero(),a={work:0},F=form(s,ledger,verification,a);t.originalAdmission=a.work;if(!F)return {status:"UNKNOWN",reason:"base-refused",cost:t};
 const {base}=F;t.construction=F.construction;
 const warm=mode==="ledger"||mode==="hybrid",cache=mode==="cache"||mode==="hybrid"||mode==="atlas";
 if(initial!==null&&!warm)throw Error("checkpoint requires ledger mode");
 if(prior!==null){
  const audit={};
  if(initial!==null||prior.status!=="verified"||prior.mode!==mode||!same(prior.ledger,ledger)||prior.rows?.length+intentions.length>128||!verify(s,prior,verification,audit))return {status:"UNKNOWN",reason:"prior-refused",cost:t};
  t.resumeAdmission=total(audit.cost);
 }
 const start=prior?.initial??initial??empty(base),active=prior?.final??start,h=warm?M.openConflict(base,active,verification):null;
 if(warm){t.openAdmission=h.verificationWork;if(h.status!=="admitted")return {status:"UNKNOWN",reason:"checkpoint-refused",cost:t};}
 const rows=prior?copy(prior.rows):[],roots=rows.flatMap((q,i)=>q.status!=="UNKNOWN"&&!reused(q)?[i]:[]);let prefix=active.clauses.length;
 const first=rows.length;
 for(const intention of intentions){
  const L=assumptions(s,intention);let hit=null;t.queryPreparation+=L.length+1;
  if(cache)for(const j of roots){
   const old=rows[j];t.cacheScan+=1+old.assumptions.length*L.length+L.length;
   if(old.status==="SAT"&&satisfies(old.decision.witness,L)||old.status==="UNSAT"&&subset(old.assumptions,L)){hit=j;break;}
  }
  if(hit!==null){const old=rows[hit];rows.push({intention:copy(intention),assumptions:L,status:old.status,reused:hit,...(old.status==="SAT"?{pair:result(s,old.decision.witness,L)}:{})});continue;}
  if(mode==="atlas"){
   const hit=atlasLookup(s,intention,rows,roots,t);
   if(hit){rows.push({intention:copy(intention),assumptions:L,status:"SAT",pairRefs:hit.refs,pair:hit.pair});continue;}
  }
  // Warm path uses the exact existing SG-024 admission mechanism.
  // The source preparation charge includes all rows scanned for width.
  let q,decision,added=0,prefixBefore=prefix;
  if(warm){
   t.queryPreparation+=weight(base)+2*L.length;
   q=h.query(L,{work,verification,learning});decision=q.result;added=q.learning?.added??0;prefix+=added;t.learning+=q.learning?.work??0;
  }else{
   const source=sourceFor(base,[],L);t.queryPreparation+=weight(source);decision=C.solve(source,{work,verification});
  }
  t.producer+=decision?.metrics?.work??0;t.decisionVerification+=decision?.verificationWork??0;
  const status=decision?.status==="exact"?decision.decision:"UNKNOWN",r={intention:copy(intention),assumptions:L,status,prefix:prefixBefore,added,decision:decision??null,...(warm?{learning:q.learning??null}:{})};
  if(status==="SAT")r.pair=result(s,decision.witness,L);
  rows.push(r);if(status!=="UNKNOWN")roots.push(rows.length-1);
 }
 const final=warm?h.checkpoint():empty(base);t.checkpoint+=1+final.clauses.reduce((a,c)=>a+c.length+1,0);
 // Charge prefix scans retrospectively without taking artificial per-query snapshots.
 if(warm){const sizes=[0];for(const c of final.clauses)sizes.push(sizes.at(-1)+c.length+1);for(const q of rows.slice(first))if(!reused(q))t.queryPreparation+=sizes[q.prefix];}
 const r={source:bind(s),ledger,mode,initial:start,final,rows,cost:t};
 const audit={};if(!verify(s,r,verification,audit))return {status:"UNKNOWN",reason:"replay-refused",cost:{...t,...audit.cost},rows};
 Object.assign(t,audit.cost);
 return {...r,status:"verified",total:total(t),exact:rows.filter(q=>q.status!=="UNKNOWN").length,reused:rows.filter(reused).length,ledgerClauses:final.clauses.length,ledgerLiterals:final.clauses.reduce((a,c)=>a+c.length,0),newExact:rows.slice(first).filter(q=>q.status!=="UNKNOWN").length,newReused:rows.slice(first).filter(reused).length,transcriptBytes:JSON.stringify({initial:start,final,rows}).length};
}
function verify(s,r,verification=20000000,audit={}){
 const t={replayConstruction:0,replayOriginalAdmission:0,replayLedger:0,replayPreparation:0,replayDecisions:0,replayCache:0};
 try{
  if(!limit(verification)||!valid(s)||r?.source!==bind(s)||!["cold","ledger","cache","hybrid","atlas"].includes(r.mode)||!Array.isArray(r.rows)||!r.rows.length||r.rows.length>128)return false;
  const a={work:0},F=form(s,r.ledger,verification,a);t.replayOriginalAdmission=a.work;if(!F)return false;t.replayConstruction=F.construction;
  const base=F.base,warm=r.mode==="ledger"||r.mode==="hybrid",cache=r.mode==="cache"||r.mode==="hybrid"||r.mode==="atlas";
  const b={work:0};if(!M.verifyLedger(base,r.final,verification,b))return false;t.replayLedger=b.work;
  if(r.initial?.source!==bind(base)||!Array.isArray(r.initial.clauses)||!Number.isSafeInteger(r.initial.revision)||r.initial.revision<0||!same(r.initial.clauses,r.final.clauses.slice(0,r.initial.clauses.length)))return false;
  if(!warm&&(!same(r.initial,empty(base))||!same(r.final,empty(base))))return false;
  let prefix=r.initial.clauses.length,revision=r.initial.revision;
  for(let i=0;i<r.rows.length;i++){
   const q=r.rows[i],L=assumptions(s,q.intention);if(!same(L,q.assumptions)||!["SAT","UNSAT","UNKNOWN"].includes(q.status))return false;
   if(q.pairRefs!==undefined){
    if(r.mode!=="atlas"||q.reused!==undefined||q.status!=="SAT"||!Array.isArray(q.pairRefs)||q.pairRefs.length!==2)return false;
    const w=[];for(const x of q.pairRefs){if(!Number.isInteger(x.row)||x.row<0||x.row>=i||!["x","y"].includes(x.side))return false;const old=r.rows[x.row];if(old.status!=="SAT"||reused(old))return false;w.push(old.pair[x.side]);}
    const pair=makePair(w[0],w[1]);t.replayCache+=s.n+q.intention.inputs.length+1;
    if(!pair.difference.length||q.intention.inputs.some(v=>pair.difference.includes(v))||q.intention.target!==null&&!pair.difference.includes(q.intention.target)||!same(q.pair,pair))return false;
    continue;
   }
   if(q.reused!==undefined){
    if(!cache||!Number.isInteger(q.reused)||q.reused<0||q.reused>=i)return false;const old=r.rows[q.reused];
    if(reused(old)||old.status!==q.status||q.status==="UNKNOWN")return false;
    t.replayCache+=1+old.assumptions.length*L.length+L.length;
    if(q.status==="SAT"){if(!satisfies(old.decision.witness,L)||!same(q.pair,result(s,old.decision.witness,L)))return false;}
    else if(!subset(old.assumptions,L)||q.pair!==undefined)return false;
    continue;
   }
   if(q.prefix!==prefix||!Number.isInteger(q.added)||q.added<0||prefix+q.added>r.final.clauses.length||!warm&&q.added!==0)return false;
   if(warm){if(q.learning?.added!==q.added&&q.learning!==null)return false;if(q.learning?.status==="admitted")revision++;}
   const source=sourceFor(base,r.final.clauses.slice(0,prefix),L);t.replayPreparation+=weight(source);prefix+=q.added;
   if(q.status==="UNKNOWN"){if(q.decision?.status==="exact"||q.pair!==undefined)return false;continue;}
   const a={work:0};if(q.decision?.decision!==q.status||!C.verify(source,q.decision,verification,a))return false;t.replayDecisions+=a.work;
   if(q.status==="SAT"){
    const pair=result(s,q.decision.witness,L);t.replayCache+=2*weight(s)+s.n;
    if(!holds(s,pair.x)||!holds(s,pair.y)||!pair.difference.length||!same(q.pair,pair)||q.intention.inputs.some(v=>pair.difference.includes(v))||q.intention.target!==null&&!pair.difference.includes(q.intention.target))return false;
   }else if(q.pair!==undefined)return false;
  }
  return prefix===r.final.clauses.length&&revision===r.final.revision;
 }catch{return false;}finally{audit.cost=t;}
}
return {run,verify};
}
module.exports=makePersistent(require('./conflict_ground.js'),require('./ground_memory.js'));
