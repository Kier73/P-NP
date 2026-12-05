// SG-036: compare LBD-first retention using broad recency versus actual effective-use tie-breaks.
"use strict";
const C=require("../src/conflict_ground.js");
const P=require("../src/intention_portfolio.js");
const T=require("../evidence/SG-035-targets.json");
const rows=[];
const policies=[
  ["retain-all","none"],
  ["fifo","fifo"],
  ["lbd-recency","lbd-recency"],
  ["lbd-fifo","lbd-fifo"],
  ["lbd-use-rate","lbd-use-rate"],
  ["lbd-use-count","lbd-use-count"]
];
const expected={
  "lbd-recency":{
    "192/0":[2161,1473,69996],"192/1":[2027,1483,72699],
    "384/0":[1290,861,64535],"384/1":[1339,879,65485]
  },
  "lbd-fifo":{
    "192/0":[2067,1473,71373],"192/1":[2114,1540,73282],
    "384/0":[1286,873,66367],"384/1":[1387,876,64725]
  }
};
const tinyUnsat={kind:"cnf",n:3,clauses:Array.from({length:8},(_,mask)=>[1,2,3].map((v,i)=>(mask>>i)&1?-v:v))};
const proofTests=[];
for(const [policy,retention] of policies.filter(x=>x[1]!=="none")){
  for(const propagation of ["indexed","watched"]){
    const r=C.solve(tinyUnsat,{work:500000,verification:500000,retainLearned:true,retention,activeLearnedCap:1,propagation});
    const verified=C.verify(tinyUnsat,r,500000,{});
    const tampered={...r,learned:r.learned.map(c=>c.slice())};
    tampered.learned[tampered.learned.length-1]=[1];
    const rejected=!C.verify(tinyUnsat,tampered,500000,{});
    if(r.status!=="exact"||r.decision!=="UNSAT"||!verified||!rejected||
       r.metrics.retention.deletedLearned<1||r.metrics.retention.protectedOverflow<1||r.learned.length!==4)
      throw new Error("proof archive regression failed: "+policy+"/"+propagation);
    proofTests.push({policy,propagation,decision:r.decision,archiveClauses:r.learned.length,
      deleted:r.metrics.retention.deletedLearned,protectedOverflow:r.metrics.retention.protectedOverflow,
      independentlyVerified:verified,tamperedArchiveRejected:rejected});
  }
}
for(const target of T.targets){
  const source=target.source,cap=P.cap(source),arms={};
  for(const [name,retention] of policies){
    const proposal=C.propose(source,{work:cap,verification:cap,retainLearned:true,
      diagnostics:true,branching:"activity",propagation:"indexed",
      ...(retention==="none"?{}:{retention,activeLearnedCap:32})});
    let verificationWork=0,independentlyVerified=false;
    if(proposal.status==="proposal"){
      const audit={};
      independentlyVerified=C.verify(source,{...proposal,status:"exact"},cap-proposal.metrics.work,audit);
      verificationWork=audit.work||0;
    }
    const totalWork=proposal.metrics.work+verificationWork;
    if(totalWork>cap)throw new Error("cap exceeded "+target.n+"/"+target.j+"/"+name);
    const m=proposal.metrics,archive=proposal.learned||proposal.consequences||[];
    const retentionStats=m.retention||{policy:"none",activeLearned:0,deletedLearned:0};
    const q=m.diagnostics.retentionQuality;
    if(archive.length!==m.learned)throw new Error("proof archive count mismatch "+target.n+"/"+target.j+"/"+name);
    if(retention!=="none"){
      if(retentionStats.activeLearned>32+retentionStats.protectedOverflow+retentionStats.workLimitedOverflow)
        throw new Error("active cap overflow unaccounted "+target.n+"/"+target.j+"/"+name);
      if(q.active.clauses+q.evicted.clauses!==m.learned)
        throw new Error("active/evicted quality totals do not match archive "+target.n+"/"+target.j+"/"+name);
      for(const bucket of [q.active,q.evicted]){
        if(bucket.effectiveUses>bucket.postAssertTouches)
          throw new Error("effective use count exceeds post-assert touches "+target.n+"/"+target.j+"/"+name);
        if(bucket.effectiveUses!==bucket.subsequentUses)
          throw new Error("effective-use telemetry diverges from diagnostics "+target.n+"/"+target.j+"/"+name);
      }
    }
    if(proposal.status==="proposal"&&!independentlyVerified)
      throw new Error("independent verifier refused "+target.n+"/"+target.j+"/"+name);
    const key=target.n+"/"+target.j;
    if(expected[name]){
      const want=expected[name][key];
      if(!want||m.decisions!==want[0]||m.conflicts!==want[1]||m.propagations!==want[2])
        throw new Error("reference trajectory changed for "+name+": "+key);
    }
    arms[name]={status:proposal.status==="proposal"?(independentlyVerified?proposal.decision:"verification-refused"):"UNKNOWN",
      proposalStatus:proposal.status,reason:proposal.reason||null,proposalWork:m.work,
      verificationWork,totalWork,cap,decisions:m.decisions,conflicts:m.conflicts,
      propagations:m.propagations,learned:m.learned,archiveClauses:archive.length,
      independentlyVerified,retention:retentionStats,retentionQuality:q||null};
  }
  rows.push({source:{n:target.n,j:target.j},arms});
}
const aggregate={};
for(const row of rows)for(const [policy,a] of Object.entries(row.arms)){
  if(!aggregate[policy])aggregate[policy]={decisions:0,conflicts:0,propagations:0,learned:0,deleted:0,active:0,work:0,
    activeMeanLbdSum:0,activeClauses:0,activeEffectiveUses:0,activeTouches:0,
    evictedMeanLbdSum:0,evictedClauses:0,evictedEffectiveUses:0,evictedTouches:0};
  const z=aggregate[policy],q=a.retentionQuality;
  z.decisions+=a.decisions;z.conflicts+=a.conflicts;z.propagations+=a.propagations;
  z.learned+=a.learned;z.work+=a.totalWork;z.deleted+=a.retention.deletedLearned||0;
  z.active+=a.retention.activeLearned||0;
  if(q){
    z.activeMeanLbdSum+=q.active.lbdTotal;z.activeClauses+=q.active.clauses;
    z.activeEffectiveUses+=q.active.effectiveUses;z.activeTouches+=q.active.postAssertTouches;
    z.evictedMeanLbdSum+=q.evicted.lbdTotal;z.evictedClauses+=q.evicted.clauses;
    z.evictedEffectiveUses+=q.evicted.effectiveUses;z.evictedTouches+=q.evicted.postAssertTouches;
  }
}
for(const z of Object.values(aggregate)){
  z.activeMeanLbd=z.activeClauses?z.activeMeanLbdSum/z.activeClauses:0;
  z.evictedMeanLbd=z.evictedClauses?z.evictedMeanLbdSum/z.evictedClauses:0;
  z.activeEffectiveUseRate=z.activeTouches?z.activeEffectiveUses/z.activeTouches:0;
  z.evictedEffectiveUseRate=z.evictedTouches?z.evictedEffectiveUses/z.evictedTouches:0;
}
console.log(JSON.stringify({
  experiment:"SG-036 effective-use-aware retention tie-break",
  protocol:"same four unchanged SG-035 residuals; retain-all plus five bounded policies at active cap 32; same activity branching, indexed propagation, and 3,000,000 work cap per arm; independent verification charged within the cap if a proposal appears",
  policies:{
    "lbd-recency":"highest LBD first, then least-recently-used, then larger clause",
    "lbd-fifo":"highest LBD first, then oldest clause ID",
    "lbd-use-rate":"highest LBD first, then lowest effective uses per post-assertion touch, then oldest clause ID",
    "lbd-use-count":"highest LBD first, then lowest effective-use count, then oldest clause ID",
    "fifo":"oldest clause ID, without quality ranking"
  },
  effectiveUseDefinition:"post-assertion propagation assignments, use as a conflict-analysis reason, or conflict-clause triggers; the first asserting propagation is excluded; postAssertTouches counts later visits in either indexed or watched propagation",
  proofArchiveRegression:proofTests,aggregate,results:rows
},null,2));
