// SG-036: compare retain-all with reason-safe LBD/recency active learned-clause budgets.
"use strict";
const C=require("../src/conflict_ground.js");
const P=require("../src/intention_portfolio.js");
const T=require("../evidence/SG-035-targets.json");
const rows=[];
function verifyWithinCap(source,proposal,cap){
  if(proposal.status!=="proposal")return {verified:false,work:0};
  const audit={};
  const verified=C.verify(source,{...proposal,status:"exact"},cap-proposal.metrics.work,audit);
  return {verified,work:audit.work||0};
}
const tinyUnsat={kind:"cnf",n:3,clauses:Array.from({length:8},(_,mask)=>[1,2,3].map((v,i)=>(mask>>i)&1?-v:v))};
const tinySat={kind:"cnf",n:2,clauses:[[1],[-2]]};
const proofTests=[];
for(const [name,source] of [["tiny-sat",tinySat],["tiny-unsat",tinyUnsat]]){
  const arms={};
  const policies=name==="tiny-unsat"?[
    ["retain-all",{retention:"none"}],
    ["active-cap-1",{retention:"lbd-recency",activeLearnedCap:1}],
    ["active-cap-1-watched",{retention:"lbd-recency",activeLearnedCap:1,propagation:"watched"}],
    ["active-cap-2",{retention:"lbd-recency",activeLearnedCap:2}]
  ]:[["retain-all",{retention:"none"}],["active-cap-1",{retention:"lbd-recency",activeLearnedCap:1}]];
  for(const [policy,opts] of policies){
    const r=C.solve(source,{work:500000,verification:500000,retainLearned:true,...opts});
    const external=C.verify(source,r,500000,{});
    arms[policy]={status:r.status,decision:r.decision||null,reason:r.reason||null,
      learned:r.metrics?.learned??null,retention:r.metrics?.retention||null,
      independentlyVerified:external};
    if(r.status!=="exact"||!external)throw new Error("micro-fixture failed: "+name+"/"+policy+" "+r.status+"/"+r.reason);
    const tampered={...r};
    if(r.decision==="UNSAT"){tampered.learned=r.learned.map(c=>c.slice());tampered.learned[tampered.learned.length-1]=[1];}
    else{tampered.witness=r.witness.slice();tampered.witness[0]=1-tampered.witness[0];}
    if(C.verify(source,tampered,500000,{}))throw new Error("independent verifier accepted tampered proof or witness: "+name+"/"+policy);
    if(name==="tiny-unsat"&&policy==="active-cap-1"&&(r.metrics.retention.deletedLearned<1||r.metrics.retention.protectedOverflow<1))
      throw new Error("tiny UNSAT fixture did not exercise eviction and live-reason protection");
    if(name==="tiny-unsat"&&policy==="active-cap-1-watched"&&(r.metrics.retention.deletedLearned<1||r.metrics.retention.protectedOverflow<1))
      throw new Error("watched fixture did not exercise eviction and live-reason protection");
  }
  proofTests.push({fixture:name,arms});
}
for(const target of T.targets){
  const source=target.source,cap=P.cap(source),arms={};
  const policies=[
    ["retain-all",{retention:"none"}],
    ["lbd-recency-32",{retention:"lbd-recency",activeLearnedCap:32}],
    ["lbd-recency-64",{retention:"lbd-recency",activeLearnedCap:64}],
    ["lbd-recency-128",{retention:"lbd-recency",activeLearnedCap:128}]
  ];
  for(const [name,opts] of policies){
    const proposal=C.propose(source,{work:cap,verification:cap,retainLearned:true,
      diagnostics:true,branching:"activity",propagation:"indexed",...opts});
    const verification=verifyWithinCap(source,proposal,cap);
    const totalWork=proposal.metrics.work+verification.work;
    if(totalWork>cap)throw new Error("cap exceeded "+target.n+"/"+target.j+"/"+name);
    const archive=proposal.learned||proposal.consequences||[];
    const m=proposal.metrics;
    const retention=m.retention||{policy:"none"};
    if(opts.retention!=="none"&&retention.activeLearned>retention.activeLearnedCap+retention.protectedOverflow){if(proposal.reason!=="work"||retention.workLimitedOverflow!==retention.activeLearned-retention.activeLearnedCap-retention.protectedOverflow)throw new Error("unaccounted active cap overflow "+target.n+"/"+target.j+"/"+name);}
    arms[name]={status:proposal.status==="proposal"?(verification.verified?proposal.decision:"verification-refused"):"UNKNOWN",
      proposalStatus:proposal.status,reason:proposal.reason||null,proposalWork:m.work,
      verificationWork:verification.work,totalWork,cap,decisions:m.decisions,
      conflicts:m.conflicts,propagations:m.propagations,learned:m.learned,
      archiveClauses:archive.length,independentlyVerified:verification.verified,
      retention,diagnostics:m.diagnostics};
    if(proposal.status==="proposal"&&!verification.verified)
      throw new Error("independent verifier refused "+target.n+"/"+target.j+"/"+name);
    if(archive.length!==m.learned)
      throw new Error("proof archive count mismatch "+target.n+"/"+target.j+"/"+name);
  }
  rows.push({source:{n:target.n,j:target.j},arms});
}
console.log(JSON.stringify({
  experiment:"SG-036 bounded active learned-clause retention",
  protocol:"unchanged SG-035 targets; retain-all vs LBD/recency budgets 32/64/128; same original indexed propagation, activity branching, seed/source and 3,000,000 cap per arm; verifier charged against the same cap",
  retention:"evict highest-LBD, then least-recently-used learned clauses; never evict a clause referenced as the reason for any current assignment; keep the ordered learned proof archive intact",
  proofArchiveRegression:proofTests,
  results:rows
},null,2));
