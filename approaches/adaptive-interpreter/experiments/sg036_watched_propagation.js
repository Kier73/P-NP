// SG-036: matched indexed-vs-watched propagation with verification inside one cap.
"use strict";
const C = require("../src/conflict_ground.js");
const P = require("../src/intention_portfolio.js");
const T = require("../evidence/SG-035-targets.json");
const rows = [];
for (const target of T.targets) {
  const source = target.source;
  const cap = P.cap(source);
  const arms = [];
  for (const propagation of ["indexed", "watched"]) {
    const proposal = C.propose(source, { work: cap, propagation });
    let verification = 0;
    let verified = false;
    let finalStatus = "UNKNOWN";
    let reason = proposal.reason ?? null;
    if (proposal.status === "proposal") {
      const audit = {};
      verified = C.verify(source, { ...proposal, status: "exact" }, cap - proposal.metrics.work, audit);
      verification = audit.work ?? 0;
      if (verified) {
        finalStatus = proposal.decision;
        reason = null;
      } else {
        reason = "verification-refused-or-cap";
      }
    }
    const total = proposal.metrics.work + verification;
    if (total > cap) throw new Error(`combined budget exceeded: ${target.n}/${target.j}/${propagation}`);
    arms.push({
      propagation,
      proposalStatus: proposal.status,
      decision: proposal.decision ?? null,
      finalStatus,
      reason,
      proposalWork: proposal.metrics.work,
      verificationWork: verification,
      totalWork: total,
      cap,
      decisions: proposal.metrics.decisions ?? null,
      conflicts: proposal.metrics.conflicts ?? null,
      propagations: proposal.metrics.propagations ?? null,
      jumps: proposal.metrics.jumps ?? null,
      learned: proposal.metrics.learned ?? null,
      independentlyVerified: verified
    });
  }
  rows.push({ source: { n: target.n, j: target.j }, arms });
}
console.log(JSON.stringify({
  experiment: "SG-036 indexed-vs-watched conflict propagation",
  protocol: "same four sources, same full cap, same default branching heuristic; proposal plus independent verification charged together",
  results: rows
}, null, 2));
