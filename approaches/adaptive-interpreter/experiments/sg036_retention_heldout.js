// SG-036: held-out test of learned-clause retention rankings on fresh near-threshold CNFs.
"use strict";
const crypto=require("crypto");
const C=require("../src/conflict_ground.js");
const P=require("../src/intention_portfolio.js");
const SEEDS=[3503502,3503503];
const POLICIES=[
  ["retain-all","none"],
  ["fifo","fifo"],
  ["lbd-recency","lbd-recency"],
  ["lbd-fifo","lbd-fifo"],
  ["lbd-use-rate","lbd-use-rate"],
  ["lbd-use-count","lbd-use-count"]
];
function generator(seed){
  let state=seed>>>0;
  const rnd=n=>{state=(Math.imul(state,1664525)+1013904223)>>>0;return(state>>>8)%n;};
  function random(n,m,planted){
    const hidden=Array.from({length:n},()=>rnd(2)),clauses=[];
    for(let k=0;k<m;k++){
      const V=new Set();while(V.size<3)V.add(1+rnd(n));
      const clause=[...V].map(v=>rnd(2)?v:-v);
      if(planted&&!clause.some(l=>hidden[Math.abs(l)-1]===Number(l>0)))clause[0]*=-1;
      clauses.push(clause);
    }
    return {kind:"cnf",n,clauses};
  }
  // Preserve the prior campaign's deterministic 128-source differential
  // prelude so the subsequent fresh instances follow the same generator path.
  for(let i=0;i<128;i++){
    const n=3+rnd(5),s=random(n,n*(i%5),false);
    if(i%9===0)s.clauses.push([]);
    if(i%13===0)s.clauses.push([1,1,-1]);
    if(i%17===0)s.clauses.push([1,1]);
  }
  const heldout=[];
  for(const n of [24,48,96,192,384]){
    for(let j=0;j<4;j++){
      const planted=j>=2,s=random(n,Math.floor(4.26*n),planted);
      if(n>=192&&j<2){
        heldout.push({seed,n,j,source:s});
      }
    }
  }
  return heldout;
}
const sources=SEEDS.flatMap(generator);
if(sources.length!==8)throw new Error("held-out source count");
const tinyUnsat={kind:"cnf",n:3,clauses:Array.from({length:8},(_,mask)=>[1,2,3].map((v,i)=>(mask>>i)&1?-v:v))};
const sourceRecords=[];
const atomicInsertionRegression=[];
for(const propagation of ["indexed","watched"]){
  let attempted=0,interrupted=0,interruptedAfterLearning=0;
  for(let work=0;work<=1024;work++){
    const r=C.propose(tinyUnsat,{work,verification:500000,retainLearned:true,
      diagnostics:true,retention:"lbd-recency",activeLearnedCap:1,propagation});
    const m=r.metrics,archive=r.learned||r.consequences||[];
    const rt=m.retention;
    if(archive.length!==m.learned)throw new Error("interrupted construction/archive count mismatch "+propagation+"/"+work);
    if(rt.activeLearned+rt.deletedLearned+rt.terminalClauses!==m.learned)
      throw new Error("interrupted construction left partial learned state "+propagation+"/"+work);
    attempted+=rt.learnedConstructionAttempts;
    interrupted+=rt.learnedConstructionRefusals;
    if(rt.learnedConstructionRefusals>0&&m.learned>0)interruptedAfterLearning++;
  }
  if(interrupted===0||interruptedAfterLearning===0)
    throw new Error("atomic insertion regression did not hit a learned-clause construction boundary: "+propagation);
  atomicInsertionRegression.push({propagation,budgetsTested:1025,
    learnedConstructionAttempts:attempted,learnedConstructionRefusals:interrupted,
    interruptionsAfterPriorLearning:interruptedAfterLearning,
    invariant:"active learned + evicted learned + terminal proof markers = complete proof archive; failed add precharge does not mutate search/archive state"});
}
const aggregate={};
for(const [name] of POLICIES){
  aggregate[name]={decisions:0,conflicts:0,propagations:0,learned:0,work:0,
    SAT:0,UNSAT:0,UNKNOWN:0,verificationWork:0};
}
for(const item of sources){
  const source=item.source,cap=P.cap(source),arms={};
  const sourceHash=crypto.createHash("sha256").update(JSON.stringify(source)).digest("hex");
  for(const [name,retention] of POLICIES){
    const opts={work:cap,verification:cap,retainLearned:true,diagnostics:true,
      branching:"activity",propagation:"indexed",
      ...(retention==="none"?{}:{retention,activeLearnedCap:32})};
    const proposal=C.propose(source,opts);
    let verificationWork=0,independentlyVerified=false,decision=null,status="UNKNOWN";
    if(proposal.status==="proposal"){
      decision=proposal.decision;
      const audit={};
      independentlyVerified=C.verify(source,{...proposal,status:"exact"},cap-proposal.metrics.work,audit);
      verificationWork=audit.work||0;
      if(independentlyVerified)status=decision;
      else throw new Error("independent verifier refused "+item.seed+"/"+item.n+"/"+item.j+"/"+name);
    }
    const m=proposal.metrics,totalWork=m.work+verificationWork;
    if(totalWork>cap)throw new Error("work cap exceeded "+item.seed+"/"+item.n+"/"+item.j+"/"+name);
    const archive=proposal.learned||proposal.consequences||[];
    if(archive.length!==m.learned)throw new Error("archive count mismatch");
    const retentionStats=m.retention||{policy:"none",activeLearned:0,deletedLearned:0};
    const q=m.diagnostics.retentionQuality;
    if(retention!=="none"){
      if(retentionStats.activeLearned>32+retentionStats.protectedOverflow+retentionStats.workLimitedOverflow)
        throw new Error("active cap accounting");
      if(q.active.clauses+q.evicted.clauses!==m.learned-retentionStats.terminalClauses)throw new Error("active/archive partition "+item.seed+"/"+item.n+"/"+item.j+"/"+name+": active="+q.active.clauses+", evicted="+q.evicted.clauses+", archive="+m.learned+", terminal="+retentionStats.terminalClauses);
      for(const bucket of [q.active,q.evicted]){
        if(bucket.effectiveUses!==bucket.subsequentUses)throw new Error("effective-use telemetry mismatch");
        if(bucket.effectiveUses>bucket.postAssertTouches)throw new Error("effective-use exceeds touches");
      }
    }
    arms[name]={status,decision,proposalStatus:proposal.status,reason:proposal.reason||null,
      proposalWork:m.work,verificationWork,totalWork,cap,
      decisions:m.decisions,conflicts:m.conflicts,propagations:m.propagations,
      learned:m.learned,archiveClauses:archive.length,independentlyVerified,
      retention:retentionStats,retentionQuality:q||null};
    const z=aggregate[name];
    z.decisions+=m.decisions;z.conflicts+=m.conflicts;z.propagations+=m.propagations;
    z.learned+=m.learned;z.work+=totalWork;z[status]++;
    z.verificationWork+=verificationWork;
  }
  sourceRecords.push({seed:item.seed,n:item.n,j:item.j,planted:false,
    clauses:source.clauses.length,literalCount:source.clauses.reduce((n,c)=>n+c.length,0),
    cap,sha256:sourceHash,arms});
}
// Exercise proof preservation for all bounded policies and both propagators.
const proofTests=[];
for(const [policy,retention] of POLICIES.filter(x=>x[1]!=="none")){
  for(const propagation of ["indexed","watched"]){
    const r=C.solve(tinyUnsat,{work:500000,verification:500000,retainLearned:true,
      retention,activeLearnedCap:1,propagation});
    const verified=C.verify(tinyUnsat,r,500000,{});
    const tampered={...r,learned:r.learned.map(c=>c.slice())};
    tampered.learned[tampered.learned.length-1]=[1];
    const rejected=!C.verify(tinyUnsat,tampered,500000,{});
    if(r.status!=="exact"||r.decision!=="UNSAT"||!verified||!rejected||
       r.metrics.retention.deletedLearned<1||r.metrics.retention.protectedOverflow<1||
       r.learned.length!==4)throw new Error("proof archive regression failed "+policy+"/"+propagation);
    proofTests.push({policy,propagation,decision:r.decision,archiveClauses:r.learned.length,
      deleted:r.metrics.retention.deletedLearned,protectedOverflow:r.metrics.retention.protectedOverflow,
      independentlyVerified:verified,tamperedArchiveRejected:rejected});
  }
}
const report={
  experiment:"SG-036 held-out learned-clause retention generalization",
  generator:{
    family:"uniform random 3-CNF near the empirical threshold region, clause density floor(4.26*n)",
    seeds:SEEDS,prelude:"128 small differential-generator sources, with the same random-call schedule as SG-034/035 campaigns",
    selected:"unplanted j=0,1 at n=192 and n=384 for each seed; hidden assignments generated internally but not exported or passed to any solver",
    formulaIdentity:"SHA-256 of canonical JSON source {kind,n,clauses}"
  },
  protocol:"eight fresh unplanted sources; retain-all plus five bounded retention policies at active learned-clause cap 32; activity branching, indexed propagation; same source-specific cap P.cap(source) for every arm; verification charged inside the cap",
  policies:{
    "fifo":"oldest clause ID",
    "lbd-recency":"highest LBD, then least-recently-used",
    "lbd-fifo":"highest LBD, then oldest clause ID",
    "lbd-use-rate":"highest LBD, then lowest effective uses per post-assertion touch",
    "lbd-use-count":"highest LBD, then lowest raw effective-use count"
  },
  aggregate,proofArchiveRegression:proofTests,atomicInsertionRegression,results:sourceRecords
};
console.log(JSON.stringify(report,null,2));
