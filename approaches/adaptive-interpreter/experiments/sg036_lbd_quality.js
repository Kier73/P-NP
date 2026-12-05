// SG-036: measure learned-clause LBD and subsequent reuse on fixed dense residuals.
"use strict";
const C=require("../src/conflict_ground.js");
const P=require("../src/intention_portfolio.js");
const T=require("../evidence/SG-035-targets.json");
const rows=[];
const sameCore=(a,b)=>["proposalWork","decisions","conflicts","propagations","jumps","learned","proposalStatus","status","reason"].every(k=>a[k]===b[k]);
for(const target of T.targets){
  const source=target.source,cap=P.cap(source),arms={};
  for(const [name,diagnostics] of [["activity-control",false],["activity-lbd-instrumented",true]]){
    const proposal=C.propose(source,{work:cap,branching:"activity",diagnostics});
    let verificationWork=0,independentlyVerified=false,finalStatus="UNKNOWN";
    if(proposal.status==="proposal"){
      const audit={};
      independentlyVerified=C.verify(source,{...proposal,status:"exact"},cap-proposal.metrics.work,audit);
      verificationWork=audit.work||0;
      if(independentlyVerified)finalStatus=proposal.decision;
    }
    const totalWork=proposal.metrics.work+verificationWork;
    if(totalWork>cap)throw Error(`cap exceeded ${target.n}/${target.j}/${name}`);
    arms[name]={status:finalStatus,proposalStatus:proposal.status,reason:proposal.reason||null,
      proposalWork:proposal.metrics.work,verificationWork,totalWork,cap,
      decisions:proposal.metrics.decisions,conflicts:proposal.metrics.conflicts,
      propagations:proposal.metrics.propagations,jumps:proposal.metrics.jumps,
      learned:proposal.metrics.learned,diagnostics:proposal.metrics.diagnostics||null,
      independentlyVerified};
  }
  if(!sameCore(arms["activity-control"],arms["activity-lbd-instrumented"]))throw Error(`LBD instrumentation changed solver trajectory: ${target.n}/${target.j}`);
  const d=arms["activity-lbd-instrumented"].diagnostics;
  const sizes=Object.values(d.learnedClauseSizeHistogram).reduce((a,b)=>a+b,0);
  const lbdCount=Object.values(d.learnedLbdHistogram).reduce((a,b)=>a+b.clauses,0);
  if(sizes!==arms["activity-lbd-instrumented"].learned||lbdCount!==sizes)throw Error("diagnostic histogram mismatch");
  for(const [lbd,v] of Object.entries(d.learnedLbdHistogram)){
    if(v.neverReused>v.clauses||v.subsequentUses<0)throw Error(`invalid LBD reuse aggregate ${lbd}`);
  }
  rows.push({source:{n:target.n,j:target.j},arms});
}
const aggregate={};
for(const row of rows){
  const d=row.arms["activity-lbd-instrumented"].diagnostics;
  for(const [lbd,v] of Object.entries(d.learnedLbdHistogram)){
    if(!aggregate[lbd])aggregate[lbd]={clauses:0,neverReused:0,subsequentUses:0};
    aggregate[lbd].clauses+=v.clauses;
    aggregate[lbd].neverReused+=v.neverReused;
    aggregate[lbd].subsequentUses+=v.subsequentUses;
  }
}
console.log(JSON.stringify({
  experiment:"SG-036 learned-clause LBD and reuse-quality diagnostics",
  protocol:"same four unchanged SG-035 sources; two full-cap activity arms per source; diagnostic arm must exactly match uninstrumented control; each cap includes independent verification if a proposal appears",
  instrumentation:"LBD is the number of distinct decision levels represented in the learned clause at creation, measured before backtracking; counters are observational and excluded from the implementation-specific work meter",
  aggregateByLbd:aggregate,results:rows
},null,2));
