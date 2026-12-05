// SG-036: inspect learned-clause reuse and compare activity with static occurrence branching.
"use strict";
const C = require("../src/conflict_ground.js");
const P = require("../src/intention_portfolio.js");
const T = require("../evidence/SG-035-targets.json");
const rows = [];
const sameCore = (a,b) => ["work","decisions","conflicts","propagations","jumps","learned"].every(k => a.metrics[k] === b.metrics[k]);
for (const target of T.targets) {
  const source = target.source, cap = P.cap(source), arms = {};
  for (const [name, options] of [
    ["activity-control", {branching:"activity",diagnostics:false}],
    ["activity-instrumented", {branching:"activity",diagnostics:true}],
    ["occurrence-instrumented", {branching:"occurrence",diagnostics:true}]
  ]) {
    const proposal = C.propose(source, {work:cap,...options});
    let verificationWork=0, independentlyVerified=false, finalStatus="UNKNOWN";
    if (proposal.status === "proposal") {
      const audit={};
      independentlyVerified=C.verify(source,{...proposal,status:"exact"},cap-proposal.metrics.work,audit);
      verificationWork=audit.work||0;
      if(independentlyVerified) finalStatus=proposal.decision;
    }
    const totalWork=proposal.metrics.work+verificationWork;
    if(totalWork>cap) throw new Error(`cap exceeded ${target.n}/${target.j}/${name}`);
    arms[name]={status:finalStatus,proposalStatus:proposal.status,reason:proposal.reason||null,
      proposalWork:proposal.metrics.work,verificationWork,totalWork,cap,
      decisions:proposal.metrics.decisions,conflicts:proposal.metrics.conflicts,
      propagations:proposal.metrics.propagations,jumps:proposal.metrics.jumps,
      learned:proposal.metrics.learned,diagnostics:proposal.metrics.diagnostics||null,
      independentlyVerified};
  }
  if(!sameCore(
    {metrics:{...arms["activity-control"]}},
    {metrics:{...arms["activity-instrumented"]}}
  )) throw new Error(`diagnostic instrumentation changed activity trajectory: ${target.n}/${target.j}`);
  const d=arms["activity-instrumented"].diagnostics;
  const histogramCount=Object.values(d.learnedClauseSizeHistogram).reduce((a,b)=>a+b,0);
  if(histogramCount!==arms["activity-instrumented"].learned) throw new Error("learned clause histogram mismatch");
  rows.push({source:{n:target.n,j:target.j},arms});
}
console.log(JSON.stringify({
  experiment:"SG-036 conflict-learning diagnostics and branching ablation",
  protocol:"same four unchanged SG-035 targets; each arm receives the full source cap; activity control and instrumented activity must match exactly; occurrence-only selection is the treatment; independent verification is charged within each arm cap",
  instrumentation:"diagnostic counters are observational and excluded from the solver work meter; no clause deletion, retention, propagation or learning semantics are changed",
  results:rows
},null,2));
